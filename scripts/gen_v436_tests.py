"""Write copies in export format 3.1, which Lean 4.36's kernel judges, of the
files in tests/blocks and tests/compare that have an inductive type.

    scripts/gen_v436_tests.py tests/v436"""
import json, pathlib, sys

META = {"meta": {"exporter": {"name": "lean4export", "version": "3.1.0"}, "format": {"version": "3.1.0"},
                 "lean": {"githash": "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9", "version": "4.36.0"}}}
ROOT = pathlib.Path(__file__).resolve().parent.parent
# The files on which the two kernels disagree, with 4.36's verdict. It decides
# itself which types have eta or eliminate into Type, among other things.
OTHER = {
    "eta_rec_prop": "reject", "large_elim_wrong": "accept", "nested_count_wrong": "accept", "quot_eq": "reject", "quot_eq_type": "reject",
    "typed_proj_flag_wrong": "accept", "typed_proj_index_wrong": "accept", "unit_field_function": "reject", "unit_field_proof": "reject",
    "unit_field_unit": "reject", "unit_functions": "reject", "unit_no_eta_wrong": "accept", "unit_param_proof": "reject", "unit_proof": "reject",
}


def main(out):
    for source in sorted((ROOT / "tests").glob("blocks/*.ndjson")) + sorted((ROOT / "tests").glob("compare/*.ndjson")):
        lines = [json.loads(l) for l in source.read_text().splitlines()]
        if not any("inductive" in l for l in lines):
            continue
        lines[0] = META
        for l in lines:
            for t in l.get("inductive", {}).get("types", ()):
                for k in ("hasEta", "hasLargeElim", "hasProjections", "isImpredicative", "isK"):
                    del t[k]
                t["isReflexive"] = False
        path = out / source.name
        path.write_text("".join(json.dumps(l, separators=(",", ":")) + "\n" for l in lines))
        outcome = OTHER.get(source.stem.replace("_written", "")) or source.with_suffix(".yaml").read_text().split()[1]
        path.with_suffix(".yaml").write_text("outcome: %s\n" % outcome)


main(pathlib.Path(sys.argv[1]))
