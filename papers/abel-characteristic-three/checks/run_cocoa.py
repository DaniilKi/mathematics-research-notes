"""Run a CoCoA-5 file with the workspace CoCoA (see claude/COMPUTE.md); writes <file>.out; prints last lines."""
import subprocess, sys, tempfile, pathlib
src = pathlib.Path(sys.argv[1]).resolve()
cocoa = pathlib.Path(tempfile.gettempdir()) / "math-cocoa-proof-540" / "cocoa-5.4" / "CoCoAInterpreter.exe"
timeout = int(sys.argv[2]) if len(sys.argv) > 2 else 900
p = subprocess.run([str(cocoa), "--no-readline", str(src)], cwd=cocoa.parent, capture_output=True, text=True, timeout=timeout)
out = src.with_suffix(".out"); out.write_text(p.stdout + p.stderr)
print("\n".join(p.stdout.splitlines()[-4:]))
