"""Clean build, proof-dependency replay and independent numerical cross-check."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def main():
    sys.stdout.reconfigure(encoding="utf-8", errors="backslashreplace")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, help="directory containing the pinned Lean and Lake")
    parser.add_argument("--log", type=Path, help="also save the complete run log here")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    env = dict(os.environ, NO_COLOR="1", PYTHONIOENCODING="utf-8")
    if args.bin:
        env["PATH"] = str(args.bin.resolve()) + os.pathsep + env["PATH"]
    lean = shutil.which("lean", path=env["PATH"])
    lake = shutil.which("lake", path=env["PATH"])
    if not lean or not lake:
        parser.error("Lean and Lake are required. Use Elan or pass --bin.")
    log = []
    def say(line):
        log.append(line)
        print(line, flush=True)
    def run(args_, label, cwd):
        say("$ " + label)
        with subprocess.Popen(args_, cwd=cwd, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace") as process:
            lines = []
            for line in process.stdout:
                line = line.rstrip("\r\n")
                lines.append(line)
                say(line)
            if process.wait():
                raise RuntimeError(f"Failed: {label}")
            return "\n".join(lines)

    with tempfile.TemporaryDirectory(prefix="liang-path-verify-") as dirname:
        build = Path(dirname)
        for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "PathThreshold.lean", "witnesses.json"):
            shutil.copy2(root / name, build / name)
        for name in ("PathThreshold", "certificates", "scripts"):
            shutil.copytree(root / name, build / name, ignore=shutil.ignore_patterns("__pycache__"))
        say("Clean source tree. No project oleans or build cache copied.")
        version = run([lean, "--version"], "lean --version", build)
        if "version 4.19.0" not in version:
            raise RuntimeError("The prepared development pins Lean 4.19.0")
        run([lake, "build"], "lake build", build)
        run([lake, "env", "lean", "-t", "0", "PathThreshold.lean"],
            "lake env lean -t 0 PathThreshold.lean", build)
        run([lake, "env", "lean", "--run", "scripts/KernelReplay.lean"],
            "lake env lean --run scripts/KernelReplay.lean", build)
        run([sys.executable, "scripts/independent.py"], "python scripts/independent.py", build)
        say("PASS: clean build, kernel recheck and independent enumeration.")
    if args.log:
        args.log.write_bytes(("\n".join(log)+"\n").encode("utf-8"))


if __name__ == "__main__":
    main()
