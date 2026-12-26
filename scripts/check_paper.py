# SPDX-License-Identifier: Apache-2.0
"""Compare the typeset table, LaTeX, version and profile digest with repository inputs."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import shutil

ROOT = Path(__file__).resolve().parents[1]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def expected_rows():
    raw = json.loads((ROOT / "data/v60_rankin_table.json").read_text(encoding="utf8"))
    data = raw["t45"] + [[k, 6, c, prior] for k, c, prior in raw["t6"]]
    require(len(data) == 30 and {x[0] for x in data} ==
            {*range(14, 22), 27, *range(44, 65)}, "Missing or duplicate comparison length")
    require(all(c < prior for _, _, c, prior in data), "Comparison order")
    return sorted(map(tuple, data))


def check_table(text, expected):
    rows = re.findall(r"(?<![\d.])(\d{2})\s+([456])\s+(\d{1,2}\.\d{6})\s+(\d{1,2}\.\d{6})(?!\d)",
                      text.replace("&", " "))
    got = sorted((int(k), int(t), int(c.replace(".", "")), int(b.replace(".", "")))
                 for k, t, c, b in rows)
    require(got == expected, "The table differs from the exact integer data")


def main():
    expected = expected_rows()
    source = (ROOT / "paper/main.tex").read_text(encoding="utf8")
    pdf = ROOT / "dist/Donahue_2026_erdos142_battlespace_campaign_v60.pdf"
    if shutil.which("pdftotext"):
        text = subprocess.check_output(["pdftotext", "-layout", "-enc", "UTF-8", str(pdf), "-"],
                                       encoding="utf8")
    else:
        import pymupdf
        with pymupdf.open(pdf) as document:
            text = "\\n".join(page.get_text() for page in document)
    version = (ROOT / "VERSION").read_text(encoding="utf8").strip()
    for path in ("CITATION.cff", "lakefile.toml", "README.md", "paper/main.tex"):
        require(version in (ROOT / path).read_text(encoding="utf8"), f"Version missing in {path}")
    digest = hashlib.sha256((ROOT / "data/two_regime_profile.json").read_bytes()).hexdigest()
    for value in (source, text):
        check_table(value, expected)
        for token in (version, digest[:32], digest[32:], "2.505331884317274",
                      "2.505331884317275", "2.085825612768750", "2.085825612768751"):
            require(token in value, f"Missing {token} in the source or typeset article")
        for changed in (value.replace("6.036650", "6.036649", 1), value + "\n14 4 6.036650 6.036812"):
            try:
                check_table(changed, expected)
            except ValueError:
                continue
            raise ValueError("Modified or duplicated row escaped detection")
    print("30 comparisons, both brackets, version and profile digest agree in LaTeX and PDF.")
    print("Changed and duplicated rows rejected in both representations.")


if __name__ == "__main__":
    main()
