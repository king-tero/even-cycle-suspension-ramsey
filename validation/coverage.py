"""Inventory proof bodies and axioms. Type checking is done by the kernels."""

import hashlib
import json
import sys
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    source, targets = map(Path, sys.argv[1:])
    requested = targets.read_text(encoding="utf-8").splitlines()
    required = set(requested)
    require(
        len(required) == len(requested) > 0 and "" not in required,
        "Duplicate or empty target list",
    )
    names = {0: ""}
    seen, axioms = set(), set()
    digest = hashlib.sha256()
    with source.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        meta = json.loads(header)["meta"]
        require(meta["format"]["version"] == "3.1.0", "Unexpected export format")
        require(
            meta["exporter"] == {"name": "lean4export", "version": "3.1.0"},
            "Unexpected exporter",
        )
        require(
            meta["lean"]
            == {
                "version": "4.34.1",
                "githash": "5045d0056413266e57c625dcd7c365b10e377c52",
            },
            "Unexpected Lean version",
        )
        for line in stream:
            digest.update(line)
            row = json.loads(line)
            if "ie" in row or "il" in row:
                continue  # Expressions and universe levels do not introduce declarations.
            if "in" in row:
                index = row["in"]
                require(index not in names, "Duplicate name index")
                obj = row["str"] if "str" in row else row["num"]
                parent = names[obj["pre"]]
                part = obj["str"] if "str" in row else str(obj["i"])
                names[index] = (parent + "." if parent else "") + part
                continue
            ((kind, decl),) = row.items()
            if kind == "inductive":
                for group in ("ctors", "recs", "types"):
                    for item in decl[group]:
                        require(
                            item["isUnsafe"] is False, "Unsafe inductive declaration"
                        )
                continue
            require(
                kind in {"thm", "def", "opaque", "axiom", "quot"}, f"Unexpected {kind}"
            )
            name = names[decl["name"]]
            if kind in {"axiom", "opaque"}:
                require(decl["isUnsafe"] is False, f"Unsafe declaration {name}")
            if kind == "def":
                require(decl["safety"] == "safe", f"Unsafe definition {name}")
            if kind in {"thm", "def", "opaque"}:
                require(
                    type(decl.get("value")) is int and decl["value"] >= 0,
                    f"Missing body {name}",
                )
            if kind == "thm":
                require(name not in seen, f"Duplicate theorem {name}")
                seen.add(name)
            if kind == "axiom":
                require(name not in axioms, f"Duplicate axiom {name}")
                axioms.add(name)
    require(not required - seen, f"Missing targets {sorted(required - seen)}")
    require(axioms == {"propext", "Classical.choice", "Quot.sound"}, f"Axioms {axioms}")
    print(f"Covered {len(required)} theorems with proof bodies")
    print("Declared axioms", *sorted(axioms))
    print("Export SHA256", digest.hexdigest())


if __name__ == "__main__":
    main()
