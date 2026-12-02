"""Check scientific files, their commitment, the TSA nonce, signature and trust chain."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import ssl
import subprocess

ROOT_FINGERPRINT = "552f7bdcf1a7af9e6ce672017f4f12abf77240c78e761ac203d1d9d20ac89988"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--openssl", default="openssl")
    parser.add_argument("--ca-file", type=Path, help="optional independently trusted PEM bundle")
    args = parser.parse_args()
    evidence = Path(__file__).resolve().parent
    root = evidence.parent
    manifest = evidence / "research-files.sha256"
    commitment = evidence / "commitment.txt"
    digest = sha256(manifest.read_bytes()).hexdigest()
    if not re.search("^SHA-256 of the exact UTF-8 bytes of priority/research-files[.]sha256: "
                     + digest + "$", commitment.read_text(encoding="utf-8"), re.M):
        raise ValueError("Commitment does not match manifest")
    lines = manifest.read_text(encoding="utf-8").splitlines()
    observed = set()
    for line in lines:
        expected, rel = line.split("  ", 1)
        path = (root / rel).resolve()
        if not path.is_relative_to(root) or path in observed:
            raise ValueError(f"Invalid manifest path: {rel}")
        observed.add(path)
        if sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError(f"File digest mismatch: {rel}")
    print(f"Verified {len(observed)} scientific files and the manifest commitment.", flush=True)
    ca = args.ca_file or evidence / "DigiCert-Trusted-Root-G4.pem"
    if not args.ca_file:
        der = ssl.PEM_cert_to_DER_cert(ca.read_text(encoding="ascii"))
        if sha256(der).hexdigest() != ROOT_FINGERPRINT:
            raise ValueError("Root fingerprint differs from DigiCert's published fingerprint")
    for parameter, file in [("-data", commitment), ("-queryfile", evidence / "request.tsq")]:
        subprocess.run([args.openssl, "ts", "-verify", "-in", str(evidence / "response.tsr"),
                        parameter, str(file), "-CAfile", str(ca)], check=True)
    print("PASS: timestamp matches the committed data and the original request.")


if __name__ == "__main__":
    main()
