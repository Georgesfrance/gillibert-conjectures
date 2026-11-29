"""Run from the pinned Mathlib checkout under lake env python."""
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parent
order = json.loads((root / "order.json").read_text(encoding="utf-8-sig"))
with tempfile.TemporaryDirectory() as tmp:
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([tmp, env.get("LEAN_PATH", "")])
    for name in order:
        source = root / "lean" / (name + ".lean")
        subprocess.run(["lean", "--root=" + str(root / "lean"), "-o",
                        str(Path(tmp) / (name + ".olean")), str(source)], env=env, check=True)
    report = subprocess.check_output(["lean", "--root=" + str(root), str(root / "Audit.lean")],
                                     env=env, text=True, encoding="utf-8")
    targets = re.findall(r"^#print axioms (\S+)", (root / "Audit.lean").read_text(encoding="utf-8-sig"), re.M)
    for target in targets:
        match = re.search(re.escape("'" + target + "' depends on axioms:") + r"\s*\[([^\]]*)\]", report)
        if not match or set(match[1].replace(" ", "").replace("\n", "").split(",")) != {
            "propext", "Classical.choice", "Quot.sound"
        }:
            raise SystemExit("Unexpected axiom report for " + target)
    print(report)
