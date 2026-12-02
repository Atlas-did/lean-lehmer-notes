"""Build the project and enforce an explicit axiom whitelist for audited declarations."""

import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BUNDLED_MODULES = ("Lehmer2", "Lehmer3", "Lehmer4", "Lehmer5",
                   "LehmerSmallOmega", "KPhiSmallOmega")


def check_output(output, expected):
    found = {}
    for name, axioms in re.findall(
        r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output
    ):
        found[name] = {a.strip() for a in axioms.split(",") if a.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", output):
        found[name] = set()
    missing = expected - found.keys()
    unexpected = {name: sorted(found[name] - ALLOWED)
                  for name in expected & found.keys() if found[name] - ALLOWED}
    if missing or unexpected:
        raise ValueError(f"Missing declarations: {sorted(missing)}; disallowed axioms: {unexpected}")
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-build", action="store_true")
    args = parser.parse_args()
    # The full dependency closure is checked below by Lean's #print axioms.
    sources = list(ROOT.glob("*.lean")) + list((ROOT / "standalone").glob("*.lean"))
    for source in sources:
        if re.search(r"\b(?:sorry|admit|axiom)\b", source.read_text(encoding="utf-8-sig")):
            raise ValueError(f"Unfinished proof or explicit axiom in {source.relative_to(ROOT)}")
    bundle = (ROOT / "standalone" / "KPhiSmallOmega.lean").read_text(encoding="utf-8-sig")
    for module in BUNDLED_MODULES:
        source = (ROOT / f"{module}.lean").read_text(encoding="utf-8-sig")
        body = re.sub(r"(?m)^import [^\n]*\n", "", source).strip()
        if body not in bundle:
            raise ValueError(f"Standalone export is out of sync with {module}.lean")
    if not args.skip_build:
        subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    audit = (ROOT / "AxiomAudit.lean").read_text(encoding="utf-8-sig")
    expected = set(re.findall(r"^#print axioms (\S+)$", audit, re.MULTILINE))
    if not expected:
        raise ValueError("No audited declarations configured")
    result = subprocess.run(["lake", "env", "lean", "AxiomAudit.lean"], cwd=ROOT,
                            text=True, encoding="utf-8", errors="replace",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="")
    result.check_returncode()
    check_output(result.stdout, expected)
    print(f"PASS: {len(expected)} declarations; only {', '.join(sorted(ALLOWED))} allowed.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        print(f"Verification failed: {exc}", file=sys.stderr)
        sys.exit(1)
