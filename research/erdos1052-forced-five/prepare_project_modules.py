"""Create public Lean modules for the direct formal-conjectures integration audit."""
from pathlib import Path
import sys

source = Path(__file__).resolve().parent
target = Path(sys.argv[1]).resolve()
if source == target:
    raise SystemExit("Choose a separate build directory.")
target.mkdir(parents=True, exist_ok=True)
for name in ("ForcedFiveH1", "UnitaryForcesFive"):
    lines = (source / f"{name}.lean").read_text().splitlines()
    imports = [line.replace("import ", "public import ", 1)
               for line in lines if line.startswith("import ")]
    body = "\n".join(line for line in lines if not line.startswith("import ")).strip()
    module = "module\n\n" + "\n".join(imports) + "\n\n@[expose] public section\n\n" + body + "\n"
    (target / f"{name}.lean").write_text(module)
