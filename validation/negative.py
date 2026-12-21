"""Check that both kernels reject a well-formed record with a proof of the wrong type."""

import json
import subprocess
import sys
from pathlib import Path


def run(name, command):
    proc = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    Path(name + ".log").write_bytes(proc.stdout)
    return proc.returncode


def main():
    ron, nano, config = sys.argv[1:]
    rows = Path("control.ndjson").read_bytes().splitlines(keepends=True)
    last = json.loads(rows[-1])
    theorem = last["thm"]
    theorem["value"] = theorem["type"]
    corrupt = (
        b"".join(rows[:-1]) + json.dumps(last, separators=(",", ":")).encode() + b"\n"
    )
    Path("wrong.ndjson").write_bytes(corrupt)
    for stem in ("control", "wrong"):
        data = json.loads(Path(config).read_text())
        data["export_file_path"] = stem + ".ndjson"
        cfg = stem + ".json"
        Path(cfg).write_text(json.dumps(data, indent=2) + "\n")
        r = run(
            stem + "-ron", [ron, "--jobs=1", "--verified", data["export_file_path"]]
        )
        n = run(stem + "-nano", [nano, cfg])
        print(f"{stem} con-ron={r} nanoda={n}")
        if stem == "control" and (r != 0 or n != 0):
            raise ValueError("A kernel rejected the unmodified control")
        if stem == "wrong":
            ron_log = Path("wrong-ron.log").read_bytes()
            nano_log = Path("wrong-nano.log").read_bytes()
            if (
                r != 1
                or b"type mismatch in theorem [at theorem Suspension.Transfer.coordinate_pair_separator,"
                not in ron_log
            ):
                raise ValueError("Expected a type mismatch from con-ron")
            if n != 101 or b"self.def_eq(u, v)" not in nano_log:
                raise ValueError("Expected failed definitional equality from Nanoda")


if __name__ == "__main__":
    main()
