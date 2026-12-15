"""Exhaustive replay of the packed seed rules, residual measures and lower witnesses."""
from ast import literal_eval
from pathlib import Path
import re


def tables(module="Data"):
    src = Path(f"ScheduleCollusion/Tree/{module}.lean").read_text()
    for name, body in re.findall(r"def (?:Tree\.)?(\w+) : Table where\n(.*?)\n\n", src, re.S):
        items = re.split(r"^  (\w+) := ", body, flags=re.M)
        yield name, {k: literal_eval(v.strip().capitalize() if k == "join" else v.strip())
                     for k, v in zip(items[1::2], items[2::2])}


def replay(t, *, show=False, monotone=False):
    edges = list(zip(t["parents"], range(1, len(t["parents"]) + 1)))
    n, m = len(edges) + 1, 1 << len(edges)
    d, g, b = t["den"], t["gain"], t["width"]
    assert d > 0 and all(0 <= i < j for i, j in edges)
    words = [word for block in t["rows"] for word in block]
    assert len(words) == m
    assert all(len(block) == 32 for block in t["rows"][:-1])
    p = [[(w >> (i*b)) % (1 << b) for i in range(n * (1 + t["join"]))] for w in words]
    cost = value = 0
    c = [[0]*n for _ in words]
    for u in range(m):
        for j, (a, z) in enumerate(edges):
            v = u ^ (1 << j)
            assert p[v][a] + p[v][z] <= p[u][a] + p[u][z] + g
            if monotone:
                winner = z if u >> j & 1 else a
                assert p[v][winner] <= p[u][winner]
            if t["join"]:
                assert p[v][n+a] + p[v][n+z] == p[u][n+a] + p[u][n+z]
            if g and not monotone:
                w = t["dual"][u][j]
                assert w >= 0
                cost += w
                for i in (a, z):
                    c[u][i] -= w
                    c[v][i] += w
    for u in range(m):
        sources = set(range(n)) - {a if u >> j & 1 else z for j, (a, z) in enumerate(edges)}
        assert sum(p[u][:n]) == d
        if show:
            winners = [j+1 for j in range(n-1) if u >> j & 1]
            print(f"{winners}   {p[u][:n]}   {p[u][n:] if t['join'] else ''}")
        if len(sources) == 1:
            i = sources.pop()
            assert p[u][i] == d
            value += c[u][i]
        else:
            value += min(c[u])
        if t["join"]:
            assert p[u][n] == 0 and sum(p[u][n:]) + p[u][0] == d
    assert monotone or (not g or cost > 0) and d * value == g * cost
    return m, m * len(edges)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("This replay requires Python assertions")
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show", help="print every lottery for the named tree")
    args = parser.parse_args()
    data = dict(tables())
    assert len(data) == 20
    assert {name for name, t in data.items() if t["gain"]} == {"path3", "path5", "fork"}
    assert sum(t["join"] for t in data.values()) == 4
    more = Path("ScheduleCollusion/Tree/Monotone.lean").read_text()
    for name, base, den in [("pathRows", "path5", 6), ("forkRows", "fork", 8)]:
        body = more.split(f"def {name} : Table :=", 1)[1].split("}", 1)[0]
        data[name] = dict(data[base], den=den, gain=1, width=4,
                          rows=literal_eval(body.split("rows := ", 1)[1].strip()))
    broom = dict(tables("Broom"))
    assert set(broom) == {"broomRows"}
    data.update(broom)
    if args.show and args.show not in data:
        parser.error("available names are " + ", ".join(data))
    if args.show:
        t = data[args.show]
        print(f"Parents {t['parents']}, denominator {t['den']}")
        print("Winning children   Lottery   Auxiliary measure")
    rows, flips = zip(*(replay(t, show=args.show == name, monotone=name in {"pathRows", "forkRows", "broomRows"})
                        for name, t in data.items()))
    print(f"{len(data)} tables, {sum(rows)} orientations, {sum(flips)} directed reversals.")
