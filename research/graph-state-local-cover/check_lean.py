#!/usr/bin/env python3
"""Bound peak RAM by building the 81 proof shards as small imported modules.

Uses Lean 4.28.0 + Python 3 only. LEAN may point to the exact Lean executable.
The temporary modules are generated from the original search source, with
the individual job lemmas exported rather than private. No oracle, native
decision procedure or certificate from the C++ checker is used.
"""
from pathlib import Path
import os
import subprocess
import tempfile
import time

root = Path(__file__).resolve().parent
lean = os.environ.get("LEAN", "lean")
search = (root / "LocalCoverSearch.lean").read_text(encoding="utf-8")
preamble, body = search.split("private theorem case0", 1)
cases, final = ("private theorem case0" + body).split("theorem exhaustive", 1)
jobs = [line.removeprefix("private ") for line in cases.splitlines() if line.strip()]
assert len(jobs) == 81
start = time.monotonic()

with tempfile.TemporaryDirectory(prefix="local-cover-") as temp:
    work = Path(temp)
    env = dict(os.environ, LEAN_PATH=str(work))
    def build(name, text):
        (work / (name + ".lean")).write_text(text, encoding="utf-8")
        print(f"{time.monotonic()-start:.1f}s: {name}", flush=True)
        subprocess.run([lean, "-j1", "-o", name + ".olean", name + ".lean"],
                       cwd=work, check=True, env=env)

    build("LocalCoverBase", preamble + "\nend LocalCover\n")
    imports = []
    for k in range(0,len(jobs),3):
        name = f"LocalCoverJobs{k}"
        imports.append("import " + name)
        build(name, "import LocalCoverBase\nnamespace LocalCover\n"
              "set_option maxRecDepth 4096\nset_option maxHeartbeats 0\n"
              + "\n".join(jobs[k:k+3]) + "\nend LocalCover\n")
    build("LocalCoverSearch", "\n".join(imports) + "\nnamespace LocalCover\n"
          "set_option maxRecDepth 4096\nset_option maxHeartbeats 0\n"
          "theorem exhaustive" + final)
    build("LocalCoverWitness", (root / "LocalCoverWitness.lean").read_text(encoding="utf-8"))

print(f"All checks passed in {time.monotonic()-start:.1f}s.")
