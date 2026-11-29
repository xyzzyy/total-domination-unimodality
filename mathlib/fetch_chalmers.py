"""Fetch and verify the archived Lean sources used by ManyPeaks.lean."""

import argparse
import hashlib
from io import BytesIO
from pathlib import Path
from urllib.request import urlopen
from zipfile import ZipFile

ARCHIVE_URL = (
    "https://zenodo.org/api/records/23092986/files/domination-oscillation-lean.zip/content"
)
ARCHIVE_SHA256 = "8179ad0a7421c4a91ca90123121d79687273a7d1e317d7affdeadbe2bd6220c2"
ARCHIVE_ROOT = Path("domination-oscillation-lean")
SOURCE_DIR = Path(__file__).resolve().parent / ".lake" / "chalmers"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", nargs="?", type=Path, help="Use an existing ZIP download")
    args = parser.parse_args()

    if args.archive is not None:
        data = args.archive.read_bytes()
    else:
        with urlopen(ARCHIVE_URL, timeout=60) as response:
            data = response.read()
    if hashlib.sha256(data).hexdigest() != ARCHIVE_SHA256:
        raise SystemExit("The Chalmers archive does not match the recorded SHA-256.")

    with ZipFile(BytesIO(data)) as archive:
        for member in archive.infolist():
            name = Path(member.filename)
            if not name.is_relative_to(ARCHIVE_ROOT) or member.is_dir():
                continue
            relative = name.relative_to(ARCHIVE_ROOT)
            if relative.suffix != ".lean" and relative != Path("README.md"):
                continue
            target = SOURCE_DIR / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            contents = archive.read(member)
            if not target.exists() or target.read_bytes() != contents:
                target.write_bytes(contents)

    print(f"Verified and extracted Chalmers's Lean sources to {SOURCE_DIR}")


if __name__ == "__main__":
    main()
