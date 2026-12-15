"""Check the informal broom family in NOTES with integer arithmetic."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_trees import replay


def read_table():
    text = Path("paper/NOTES.md").read_text().split("| Arm |", 1)[1]
    entries = []
    for arm, line in enumerate(text.strip().splitlines()[2:10]):
        name, *cells = [s.strip() for s in line.strip("|").split("|")]
        assert name == ("".join(str(j+1) for j in range(3) if arm >> j & 1) or "∅")
        assert len(cells) == 4
        row = []
        for k, cell in enumerate(cells):
            digits, extra = cell.split()
            assert len(digits) == 6 and digits.isdigit()
            assert extra in ("o", "a", "b", "c", "-") or (extra == "w" and k == 1)
            if k == 3:
                assert digits[1:3] == "00"
            row.append((list(map(int, digits)), extra))
        entries.append(row)
    assert len(entries) == 8
    return entries


def payments(table, m, arm, winners):
    digits, extra = table[arm][min(winners, 3)]
    return [v + (m - 4 if extra == i else 0) for v, i in zip(digits, "owlabc")]


def slacks(table, m):
    """Check all equalities and yield old minus new thrower numerators."""
    for arm in range(8):
        for k in range(4):
            p = payments(table, m, arm, k)
            assert p[0] + k*p[1] + (m-k)*p[2] + sum(p[3:]) == m-1
            if k == 0 and arm in (0, 1, 3, 7):
                assert p[{0: 0, 1: 3, 3: 4, 7: 5}[arm]] == m-1
            if k == 1 and arm == 0:
                assert p[1] == m-1
            q = payments(table, m, arm, k+1)
            assert p[0] + p[2] == q[0] + q[1]
            yield p[0] - q[0]
            for j, (near, far) in enumerate([(0, 3), (3, 4), (4, 5)]):
                if arm >> j & 1:
                    continue
                q = payments(table, m, arm | (1 << j), k)
                assert p[near] + p[far] == q[near] + q[far]
                yield p[near] - q[near]


def labelled(table, m):
    width = (m-1).bit_length()
    words = []
    for u in range(1 << (m+3)):
        k = (u % (1 << m)).bit_count()
        o, w, l, a, b, c = payments(table, m, u >> m, k)
        p = [o] + [w if u >> j & 1 else l for j in range(m)] + [a, b, c]
        words.append(sum(v << (i*width) for i, v in enumerate(p)))
    return replay(dict(parents=[0]*(m+1)+[m+1, m+2], den=m-1, gain=0, width=width,
                       join=False, rows=[words[j:j+32] for j in range(0, len(words), 32)]),
                  monotone=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("This replay requires Python assertions")
    table = read_table()
    pairs = list(zip(slacks(table, 4), slacks(table, 5), strict=True))
    assert len(pairs) == 80 and all(0 <= a <= b for a, b in pairs)
    rows, flips = zip(*(labelled(table, m) for m in [4, 5, 6, 10]))
    print(f"Informal broom extension: {len(pairs)} affine checks, "
          f"{sum(rows)} orientations, {sum(flips)} directed reversals.")
