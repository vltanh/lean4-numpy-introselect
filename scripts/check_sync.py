"""Check comparison targets, proof coverage, manuscript labels and archived counts."""

import csv
import json
import re
from pathlib import Path

import yaml

from figure import figure

ROOT = Path(__file__).resolve().parents[1]


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def statements(source):
    return re.findall(r"^theorem (\w+)\b", source, re.MULTILINE)


def check_lean():
    cfg = json.loads(read("Palomar/comparator.json"))
    metadata = yaml.safe_load(read("Palomar/formalization.yaml"))
    challenge = read("Palomar/Challenge.lean")
    solution = read("Palomar/Solution.lean")
    defs = read("Introselect/Defs.lean")
    require(defs[defs.index("@[expose]"):] in challenge, "Challenge definitions differ from Defs")
    require(re.findall(r"^(?:public )?import (.*)$", challenge, re.M) == ["Std"],
            "The standalone Challenge must import only Std")
    names = statements(challenge)
    require(names and len(names) == len(set(names)), "Missing or duplicate Challenge targets")
    require(names == statements(solution), "Challenge and Solution target lists differ")
    ns = metadata["alignment"]["namespace"]
    targets = [f"{ns}.{name}" for name in names]
    require(targets == cfg["theorem_names"], "Comparator target list differs from the Challenge")
    alignment = metadata["alignment"]["statements"]
    require(targets == [row["lean"] for row in alignment], "Metadata target list differs")
    tex = read("docs/paper/main.tex")
    for row in alignment:
        require(row["module"] == cfg["solution_module"] and row["status"] == "proved",
                f"Invalid alignment for {row['lean']}")
        require(r"\label{" + row["source"] + "}" in tex, f"Missing label {row['source']}")
    for doc in ("README.md", "docs/results.md"):
        contents = read(doc)
        for name in names:
            require(f"`{name}`" in contents, f"{doc} omits {name}")

    library = sorted((ROOT / "Introselect").rglob("*.lean"))
    modules = {"Introselect", cfg["solution_module"]}
    layout = read("docs/layout.md")
    for path in library:
        modules.add(".".join(path.relative_to(ROOT).with_suffix("").parts))
        for name in statements(path.read_text()):
            require(f"`{name}`" in layout, f"Proof index omits {name}")
    imports = set(re.findall(r"^import all (.+)$", read("scripts/Audit.lean"), re.M))
    require(imports == modules, f"Audit imports differ by {sorted(imports ^ modules)}")
    check_numbering(tex)


def check_numbering(tex):
    """Compare numbered manuscript results with the section index."""
    section = item = 0
    expected = []
    for tag in re.finditer(r"^\\(?:section\{|begin\{(theorem|lemma|corollary|proposition)\})",
                           tex, re.M):
        if tag[1] is None:
            section += 1
            item = 0
        else:
            item += 1
            expected.append(f"{tag[1].title()} {section}.{item}")
    actual = re.findall(r"^\| ((?:Theorem|Lemma|Corollary|Proposition) \d+\.\d+) \|",
                        read("docs/results.md"), re.M)
    require(actual == expected, "Manuscript numbering differs from docs/results.md")


def check_links():
    documents = [ROOT / "README.md", ROOT / "experiments/README.md", *(ROOT / "docs").glob("*.md")]
    for doc in documents:
        for link in re.findall(r"\]\(([^)]+)\)", doc.read_text()):
            if "://" in link:
                continue
            path, _, anchor = link.partition("#")
            target = doc.parent / path if path else doc
            require(target.exists(), f"Missing link {link} in {doc}")
            if anchor and target.suffix == ".md":
                headings = re.findall(r"^#+ (.+)$", target.read_text(), re.M)
                anchors = {re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-") for h in headings}
                require(anchor in anchors, f"Missing heading {link} in {doc}")


def check_measurements():
    with (ROOT / "experiments/decreasing.csv").open() as stream:
        for row in csv.DictReader(stream):
            n = int(row["n"])
            depth = 2 * (n.bit_length() - 1)
            prefix = n - 1 + depth * (n + 2 - depth)
            median = 2 * n + 2 if n % 2 == 0 else (3 * n + 1) // 2
            require(int(row["minimum_and_ordinary"]) == prefix, f"Prefix mismatch at {n}")
            require(int(row["median"]) == median, f"Full median mismatch at {n}")
            require(int(row["quantile50"]) >= prefix, f"Short quantile at {n}")
    require(figure() == read("docs/figures/decreasing.svg"), "README figure differs from data")


if __name__ == "__main__":
    check_lean()
    check_links()
    check_measurements()
    print("Lean targets, result index, manuscript labels and decreasing data agree.")
