#!/usr/bin/env python3
"""Check a Lean proof with lojok: build it, export it, check the export.

    check_proof.py MyProject.Proof MyNamespace.theoremName   # in a Lake project
    check_proof.py Proof.lean theoremName                    # a single file

Run it from the root of the Lake project, or anywhere for a single file. It
uses the Lean version that applies in that directory, which must be 4.35 or
later. The export holds the theorems and all that they depend on.

The exit code is lojok's: 0 accepted, 1 rejected, 2 declined, 3 error. A
proof that uses `sorry` also exits with 1, and a name that the module does
not have with 3.
"""

import argparse
import json
import os
import pathlib
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ERROR = 3
# What an export calls a declaration that has a name of its own.
KINDS = ("axiom", "def", "thm", "opaque", "quot")


def fail(message):
    print(f"check_proof: {message}", file=sys.stderr)
    sys.exit(ERROR)


def find_lojok():
    if "LOJOK" in os.environ:
        candidates = [pathlib.Path(os.environ["LOJOK"])]
    else:
        candidates = [HERE / "lojok", HERE.parent / "build" / "lojok"]
    for path in candidates:
        if path.is_file():
            return path
    fail(f"no lojok at {candidates[-1]}; build it with scripts/build.sh")


def run(command, **options):
    try:
        done = subprocess.run(command, text=True, **options)
    except FileNotFoundError:
        fail(f"cannot find `{command[0]}`; install Lean with elan, https://github.com/leanprover/elan")
    if done.returncode != 0:
        fail(f"`{' '.join(map(str, command))}` failed")
    return done.stdout


def read_export(path):
    """The Lean version of an export, its declarations and its axioms."""
    names = {0: ""}
    declared, axioms = set(), []

    def full(prefix, part):
        return f"{names[prefix]}.{part}" if prefix else str(part)

    with open(path, encoding="utf-8") as lines:
        version = json.loads(next(lines))["meta"]["lean"]["version"]
        for line in lines:
            # Most lines are terms; only names and declarations matter here.
            if line.startswith('{"in"'):
                entry = json.loads(line)
                if "str" in entry:
                    names[entry["in"]] = full(entry["str"]["pre"], entry["str"]["str"])
                else:
                    names[entry["in"]] = full(entry["num"]["pre"], entry["num"]["i"])
            elif not line.startswith(('{"ie"', '{"il"', '{"app"', '{"lam"', '{"forallE"')):
                entry = json.loads(line)
                for kind in KINDS:
                    if kind in entry:
                        name = names[entry[kind]["name"]]
                        declared.add(name)
                        if kind == "axiom":
                            axioms.append(name)
                if "inductive" in entry:
                    for group in entry["inductive"].values():
                        if isinstance(group, list):
                            declared.update(names[d["name"]] for d in group if isinstance(d, dict) and "name" in d)
    return version, declared, axioms


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("module", help="a module of the Lake project, or a .lean file")
    parser.add_argument("names", nargs="+", metavar="theorem", help="full names of the theorems to check")
    parser.add_argument("-j", type=int, default=1, metavar="N", help="threads for lojok (default 1)")
    parser.add_argument("--keep", metavar="FILE", help="keep the export as FILE")
    args = parser.parse_args()

    lojok = find_lojok()
    in_project = any(pathlib.Path(f).exists() for f in ("lakefile.toml", "lakefile.lean"))
    lean_env = ["lake", "env"] if in_project else []
    with tempfile.TemporaryDirectory(prefix="lojok-") as tmp:
        module, env = args.module, dict(os.environ)
        if module.endswith(".lean"):
            source = pathlib.Path(module).resolve()
            if not source.is_file():
                fail(f"no file {args.module}")
            module = source.stem
            env["LEAN_PATH"] = os.pathsep.join(filter(None, [tmp, env.get("LEAN_PATH")]))
            run([*lean_env, "lean", "-R", str(source.parent), "-o", f"{tmp}/{module}.olean", str(source)], env=env)
        elif in_project:
            run(["lake", "build", f"+{module}"])
        else:
            fail(f"no lakefile here; run this from the root of the project that has {module}, or give a .lean file")

        # elan gives `lean` and `lake` a command of their own, but not leanexport.
        prefix = run([*lean_env, "lean", "--print-prefix"], stdout=subprocess.PIPE).strip()
        exporter = pathlib.Path(prefix, "bin", "leanexport")
        if not exporter.is_file():
            fail(f"the Lean in {prefix} has no leanexport, which comes with Lean 4.35 and later")
        export = pathlib.Path(args.keep or f"{tmp}/export.ndjson")
        with open(export, "wb") as out, open(f"{tmp}/errors", "w+", encoding="utf-8") as errors:
            done = subprocess.run([*lean_env, str(exporter), module, "--", *args.names], stdout=out, stderr=errors, env=env)
            errors.seek(0)
            complaint = errors.read()
        # leanexport exits with 0 even when it does not know a name.
        if done.returncode != 0 or export.stat().st_size == 0:
            sys.stderr.write(complaint)
            fail("the export failed")
        version, declared, axioms = read_export(export)
        wanted = [name.replace("«", "").replace("»", "") for name in args.names]
        missing = [name for name in wanted if name not in declared]
        if missing:
            fail(f"{module} has no {', '.join(missing)}; give the full name, with its namespace")
        if complaint:
            sys.stderr.write(complaint)
            fail("the export is not complete")

        print(f"Lean {version}, {len(declared)} declarations, axioms: {', '.join(sorted(axioms)) or 'none'}", flush=True)
        env["MODULAR_THREAD_BUSY_WAIT_US"] = "0"
        code = subprocess.run([str(lojok), "-j", str(args.j), str(export)], env=env).returncode
    if code == 0 and "sorryAx" in axioms:
        print("incomplete: the proof uses `sorry`")
        code = 1
    sys.exit(code)


if __name__ == "__main__":
    main()
