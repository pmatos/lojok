#!/usr/bin/env python3
"""Run the small tests of the Lean Kernel Arena before the arena does.

    scripts/hunt_arena.py [--checker PATH] [--jobs N] [--out DIR]

Takes tests/ of leanprover/lean-kernel-arena as it is now, and the tests that
its open pull requests add or change, and compares lojok with the expected
outcome and with leanchecker. A test that comes as a Lean file is compiled,
which runs its code. So this is done for the arena's main branch alone: the Lean
files of a pull request are only listed, for a person to read. Nothing is sent
to the arena. Whole projects and tests that a script of the arena makes are
listed and left out; the arena's own lka.py builds those.

Exits 1 if lojok gives another verdict than the expected one."""
import argparse
import concurrent.futures
import hashlib
import os
import pathlib
import re
import shutil
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import diff_oracle

URL = "https://github.com/leanprover/lean-kernel-arena"


def git(repo, *args):
    return subprocess.run(["git", "-C", str(repo), *args], check=True, stdout=subprocess.PIPE).stdout.decode()


def fetch(repo):
    """The commits to look at: the main branch and the open pull requests,
    which are those that GitHub keeps a merge commit for."""
    if not repo.exists():
        subprocess.run(["git", "init", "-q", "--bare", str(repo)], check=True)
    refs = re.findall(r"refs/pull/(\d+)/merge", git(repo, "ls-remote", URL, "refs/pull/*/merge"))
    git(repo, "fetch", "-q", "--force", URL, "HEAD:refs/heads/main", *("refs/pull/%s/head:refs/heads/pr-%s" % (n, n) for n in refs))
    return ["main"] + ["pr-" + n for n in refs]


def field(yaml, key):
    m = re.search(r"^%s:[ \t]*(.*?)[ \t]*$" % key, yaml, re.M)
    return m.group(1).strip("\"'") if m else None


def listed(yaml, key):
    """A list of strings, on one line or on several."""
    m = re.search(r"^%s:[ \t]*(\[.*?\]|(?:\n[ \t]*- .*)+)" % key, yaml, re.M | re.S)
    if not m:
        return []
    text = m.group(1)
    items = text[1:-1].split(",") if text.startswith("[") else re.findall(r"- (.*)", text)
    return [i.strip().strip("\"'") for i in items if i.strip()]


def export(source, decls, toolchain, dest):
    """Compile a Lean file as the module Test and export the declarations."""
    home = diff_oracle.TOOLCHAINS / toolchain
    if not home.exists():
        raise RuntimeError("needs " + toolchain)
    work = dest.with_suffix(".build")
    work.mkdir(exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(work), LEAN_SYSROOT=str(home), LEAN_ABORT_ON_PANIC="1")
    shutil.copy(source, work / "Test.lean")
    subprocess.run([home / "bin" / "lean", "-o", "Test.olean", "Test.lean"], check=True, cwd=work, env=env,
                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    new = work / "new"
    with new.open("wb") as f:
        subprocess.run([home / "bin" / "leanexport", "Test", *(["--", *decls] if decls else [])], check=True, cwd=work, env=env,
                       stdout=f, stderr=subprocess.PIPE, timeout=300)
    new.rename(dest)
    shutil.rmtree(work)


def judge(tree, ref, path, checker, build):
    """(what is wrong, details) for one test, or None if all agree."""
    yaml = (tree / path).read_text(errors="replace")
    name, want = path.removeprefix("tests/").removesuffix(".yaml"), field(yaml, "outcome")
    source, lean = field(yaml, "file"), field(yaml, "leanfile")
    if lean and build and "/" in name:
        toolchain = (tree / "tests" / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
        decls = listed(yaml, "export-decls")
        key = hashlib.sha256(repr((toolchain, decls, (tree / lean).read_bytes())).encode()).hexdigest()[:16]
        nd = tree.parent / "exported" / ("%s-%s.ndjson" % (name.replace("/", "_"), key))
        try:
            if not nd.exists():
                export(tree / lean, decls, toolchain, nd)
        except (subprocess.SubprocessError, RuntimeError) as e:
            said = getattr(e, "stderr", None) or getattr(e, "stdout", None) or str(e).encode()
            return ref, name, "not built", said.decode(errors="replace").strip().replace("\n", " ")[-200:]
    elif source:
        nd = tree / source
    else:
        why = "made by a script" if field(yaml, "run") else "large"
        return ref, name, "left out", "a Lean file of a pull request" if lean and not build else why
    ours = diff_oracle.run([checker, str(nd)], 60)
    theirs = diff_oracle.run([str(diff_oracle.leanchecker(diff_oracle.oracle_for(nd))), "--from-export", str(nd)], 60)
    if want == "either":
        want = theirs.removesuffix("ed")
    if ours == want + "ed":
        return ref, name, "right", ""
    note = "" if theirs == want + "ed" else ", leanchecker: %s" % theirs
    kind = "declined" if ours == "declined" else "WRONG"
    return ref, name, kind, "expected %s, lojok: %s%s" % (want, ours, note)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--checker", default=str(ROOT / "build" / "lojok"))
    ap.add_argument("--jobs", type=int, default=os.cpu_count())
    ap.add_argument("--out", type=pathlib.Path, default=ROOT / "build" / "hunt-arena")
    a = ap.parse_args()
    a.out = a.out.resolve()
    (a.out / "exported").mkdir(parents=True, exist_ok=True)
    repo, checker = a.out / "arena.git", os.path.abspath(a.checker)
    todo = []
    for ref in fetch(repo):
        tree = a.out / ref
        shutil.rmtree(tree, ignore_errors=True)
        tree.mkdir()
        tar = subprocess.run(["git", "-C", str(repo), "archive", ref, "tests"], check=True, stdout=subprocess.PIPE).stdout
        subprocess.run(["tar", "-x", "-C", str(tree)], input=tar, check=True)
        if ref == "main":
            tests = [str(p.relative_to(tree)) for p in sorted(tree.glob("tests/**/*.yaml"))]
        else:
            changed = set(git(repo, "diff", "--name-only", "--diff-filter=d", "main..." + ref, "--", "tests").split())
            tests = [str(p.relative_to(tree)) for p in sorted(tree.glob("tests/**/*.yaml"))
                     if str(p.relative_to(tree)) in changed or any(c in p.read_text(errors="replace") for c in changed)]
        print("%s: %s, %d tests" % (ref, git(repo, "log", "-1", "--format=%h of %cs", ref).strip(), len(tests)), flush=True)
        todo += [(tree, ref, t, checker, ref == "main") for t in tests]
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        rows = list(pool.map(lambda x: judge(*x), todo))
    for ref, name, kind, note in rows:
        if kind not in ("right", "left out") or (kind == "left out" and ref != "main"):
            print("%-9s %s %s: %s" % (kind, ref, name, note))
    left = [name for _, name, kind, _ in rows if kind == "left out"]
    print("left out: " + ", ".join(left))
    print("%d tests: %s" % (len(rows), ", ".join("%s %d" % (k, sum(r[2] == k for r in rows)) for k in ("right", "WRONG", "declined", "not built", "left out"))))
    sys.exit(1 if any(r[2] in ("WRONG", "not built") for r in rows) else 0)


if __name__ == "__main__":
    main()
