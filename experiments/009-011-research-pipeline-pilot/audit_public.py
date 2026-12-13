from pathlib import Path
import re, sys
src, log = (Path(p).read_text(encoding="utf-8") for p in sys.argv[1:])
clean = re.sub(r"/-.*?-/", "", src, flags=re.S)
clean = re.sub(r"--[^\n]*", "", clean)
assert not re.search(r"\b(sorry|admit|axiom|unsafe|implemented_by|native_decide|run_tac|run_cmd)\b", clean)
names = re.findall(r"(?m)^\s*(?:@\[[^\n]+\]\s*)?(?:theorem|lemma)\s+([^\s:(\[]+)", clean)
requests = re.findall(r"(?m)^#print axioms (\S+)\s*$", clean)
assert names and len(set(requests))==len(requests) and sorted(x.split('.')[-1] for x in requests)==sorted(names), (names, requests)
reports = re.findall(r"(?m)^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",log)
assert sorted(x.split('.')[-1] for x,y in reports)==sorted(names), (names, reports)
allowed={"propext","Classical.choice","Quot.sound"}
for name, used in reports:
 extra={x.strip() for x in used.split(",") if x.strip()}-allowed
 assert not extra,(name,extra)
print("Audited public theorems:", ", ".join(x for x,y in reports))
