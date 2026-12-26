# SPDX-License-Identifier: Apache-2.0
"""Check the declared campaign audit and require a specific Lean diagnostic."""

from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORTS = 67
REPORT = re.compile(
    r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])"
)
SORRY = chr(96) + "sorry" + chr(96)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def names():
    directives = [
        line.strip() for line in (ROOT / "VerifyAxioms.lean").read_text(encoding="utf8").splitlines()
        if line.strip().startswith("#print")
    ]
    ordered = []
    for line in directives:
        match = re.fullmatch(r"#print axioms (CampaignV60\.[\w.]+)", line)
        require(match, "unexpected directive " + line)
        ordered.append(match[1])
    require(len(ordered) == len(set(ordered)) == REPORTS, "review changes to the 67 audited names")
    return ordered


def audit(code, output, expected):
    require(code == 0, f"Lean failed with exit code {code}")
    # Lean may wrap a long dependency list at a comma. Only join indented
    # continuations and still require a full, ordered report match below.
    merged = re.sub(r",\r?\n[ \t]+", ", ", output)
    lines = [line.strip() for line in merged.splitlines() if line.strip()]
    require(len(lines) == len(expected), "missing or additional axiom output")
    for name, line in zip(expected, lines):
        match = REPORT.fullmatch(line)
        require(match and match[1] == name, "wrong or malformed report for " + name)
        if match[2] is not None:
            axioms = [x.strip() for x in match[2].split(",")]
            require(len(axioms) == len(set(axioms)) and set(axioms) <= ALLOWED,
                    f"unexpected or duplicate axioms for {name}: {axioms}")


def check_diagnostic(code, output, number):
    require(code == 1, f"expected exit 1 for the altered file, got {code}")
    message = f"Probe.lean:{number}:8: error: declaration uses {SORRY}"
    actual = output.strip().replace("\\", "/")
    require(actual.split("/")[-1] == message and len(actual.splitlines()) == 1,
            "wrong negative control diagnostic: " + actual)


def lean(filename):
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", str(filename)],
        cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf8",
        timeout=600, check=False,
    )
    print(result.stdout, end="")
    return result.returncode, result.stdout


def main():
    expected = names()
    audit(*lean("VerifyAxioms.lean"), expected)
    print(f"Checked {len(expected)} ordered dependency reports.")
    with tempfile.TemporaryDirectory(dir=ROOT) as temp:
        probe = Path(temp) / "Probe.lean"
        source = (ROOT / "CampaignV60/RatLog.lean").read_text(encoding="utf8").rstrip() + "\n"
        probe.write_text(source, encoding="utf8")
        code, out = lean(probe)
        require(code == 0 and not out.strip(), "unaltered diagnostic control failed")
        probe.write_text(source + "theorem tamper_check : False := by sorry\n", encoding="utf8")
        check_diagnostic(*lean(probe), source.count("\n") + 1)
    print("Lean accepted the clean control and rejected the inserted placeholder on its exact line.")


if __name__ == "__main__":
    main()
