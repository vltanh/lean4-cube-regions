"""Verify that the standalone Challenge states the library's definitions verbatim."""

from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
START = "-- BEGIN SHARED DEFINITIONS\n"
END = "-- END SHARED DEFINITIONS\n"


def shared_definitions(path: str) -> str:
    before_end, end, _ = (ROOT / path).read_text().partition(END)
    _, start, definitions = before_end.partition(START)
    if not start or not end:
        raise SystemExit(f"{path}: missing shared definition markers")
    return definitions


if __name__ == "__main__":
    library = shared_definitions("CubeRegions/Defs.lean")
    challenge = shared_definitions("Palomar/Three/Challenge.lean")
    if library != challenge:
        raise SystemExit("Shared definitions differ between CubeRegions/Defs.lean and the Challenge")
