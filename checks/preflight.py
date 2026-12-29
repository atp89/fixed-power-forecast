"""Small repository sanity checks. Palomar performs its own certification."""
from pathlib import Path
import argparse
import json
import re
import tomllib

if not __debug__:
    raise SystemExit("Assertions must be enabled")
base = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("--schema", type=Path, help="Local copy of formalization.yaml upstream v0.4 schema")
args = parser.parse_args()
conf = json.loads((base / "comparator.json").read_text())
cfg = tomllib.loads((base / "lakefile.toml").read_text())
roots = set(cfg["lean_lib"][0]["roots"])
mod = {p.stem: p.read_text() for p in base.glob("*.lean")}
assert set(mod) == roots
challenge = conf["challenge_module"]
assert challenge != conf["solution_module"] and conf["solution_module"] in roots
assert set(conf["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
pin = json.loads((base / "lake-manifest.json").read_text())
assert pin["name"] == cfg["name"]
assert all(pkg["type"] == "git" and re.fullmatch("[0-9a-f]{40}",pkg["rev"]) for pkg in pin["packages"])
assert next(p["rev"] for p in pin["packages"] if p["name"]=="mathlib") == cfg["require"][0]["rev"]
assert (base / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0"
decl = lambda s: re.findall(r"^theorem\s+(\w+)",s,re.M)
for k,s in sorted(mod.items()):
    assert s.startswith("module\n") and len(s.splitlines())<=10000
    if k==challenge:
        assert len(s.splitlines())<=1000 and len(s.encode())<=102400
        assert all(m=="Init" or m.startswith("Mathlib.") for m in re.findall(r"^(?:public )?import (\S+)",s,re.M))
        assert not re.search(r"\b(admit|axiom|unsafe|native_decide)\b",s)
        assert s.count("sorry")==len(conf["theorem_names"])
        assert ["PhaseGrid."+n for n in decl(s)]==conf["theorem_names"]
    else:
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",s),k
        assert not re.search(r"^.*import "+challenge+r"\b",s,re.M)
assert all(any(n.split(".")[-1] in decl(s) for k,s in mod.items() if k!=challenge) for n in conf["theorem_names"])
print(len(roots),"Lean modules,",sum(len(decl(s)) for k,s in mod.items() if k!=challenge),
      "public theorem declarations outside Challenge,",len(conf["theorem_names"]),"comparison targets")
print("Local structure and dependency pins passed")
if args.schema:
    import yaml
    import jsonschema
    data=yaml.safe_load((base/"formalization.yaml").read_text())
    jsonschema.validate(data,json.loads(args.schema.read_text()))
    assert [r["lean"] for r in data["alignment"]["statements"]] == conf["theorem_names"]
    print("Schema and theorem alignment passed")
