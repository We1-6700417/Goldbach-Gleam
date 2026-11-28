"""Run the desk's own static guard (tools/goldbach.py : local_check_proof) on a candidate proof file.

Usage (from the project root, with the virtual-environment Python):
  python scripts/screen/verify_guard.py <proof.lean> [--module Conjectures.Cuts.CutXxx] [--imports a,b]

The guard function is imported read-only from the dedicated clone at lean/gp; nothing there is modified.
"""
import sys, importlib.util, os

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
repo = os.path.join(root, "lean", "gp")
spec = importlib.util.spec_from_file_location("goldbach_tool", os.path.join(repo, "tools", "goldbach.py"))
tool = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tool)

args = sys.argv[1:]
module, imports = "Conjectures.Cuts.CutPlaceholder", []
if "--module" in args:
    module = args[args.index("--module") + 1]
    args = [a for i, a in enumerate(args) if i not in (args.index("--module"), args.index("--module") + 1)]
if "--imports" in args:
    imports = [x for x in args[args.index("--imports") + 1].split(",") if x]
    args = [a for i, a in enumerate(args) if i not in (args.index("--imports"), args.index("--imports") + 1)]
path = args[0]
data = open(path, "rb").read()
gap = {"imports": imports, "module": module}
try:
    tool.local_check_proof(data, gap, tool.Path(repo))
    print("GUARD OK  file=%s  bytes=%d  module=%s" % (os.path.basename(path), len(data), module))
except (SystemExit, Exception) as e:  # the guard reports refusals through SystemExit
    print("GUARD REFUSED: %s" % (e,))
    sys.exit(1)
