"""Write RingData.lean from the two release certificates."""

import json
from pathlib import Path

MATHLIB = Path(__file__).resolve().parents[1]


def transfer_tree(sizes, prefix):
    names = {}
    lines = []

    def visit(blocks):
        if blocks not in names:
            if len(blocks) == 1:
                term = f".block {blocks[0]}"
            else:
                middle = len(blocks) // 2
                term = f".join {visit(blocks[:middle])} {visit(blocks[middle:])}"
            name = f"{prefix}_{len(names)}"
            names[blocks] = name
            lines.append(f"private def {name} : TransferTree := {term}")
        return names[blocks]

    root = visit(tuple(sizes))
    lines.append(f"def {prefix} : TransferTree := {root}")
    return lines


def generate():
    yield "import RingBalanced"
    yield ""
    yield "namespace TotalDomination.RingTransfer"
    for order in (22601, 25423):
        path = MATHLIB.parent / "verification" / f"cert_{order}.json"
        data = json.loads(path.read_text())
        m, q = data["m"], data["Q"]
        sizes = [(i + 1) * q // m - i * q // m for i in range(m)]
        yield ""
        yield from transfer_tree(sizes, f"tree{order}")
        yield ""
        yield "set_option maxRecDepth 4000 in"
        yield f"theorem tree{order}_blocks : tree{order}.blocks = List.ofFn (balancedSizes {m} {q}) := by"
        yield "  rfl"
        yield ""
        for k, count in zip(data["degrees"], data["coefficients"]):
            yield f"def certCoeff{order}_{k} : ℕ := {count}"
    yield ""
    yield "end TotalDomination.RingTransfer"


if __name__ == "__main__":
    (MATHLIB / "RingData.lean").write_text("\n".join(generate()) + "\n")
