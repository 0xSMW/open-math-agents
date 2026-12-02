"""Create auditable witness tables for the eight marked order-nine prefixes."""
from collections import deque
from itertools import permutations
from pathlib import Path

D = tuple(range(9))
MARKED = [
    (1,2,3,4,5,6,7,8,0), (1,2,3,4,5,6,0,8,7),
    (1,2,3,4,5,0,7,8,6), (1,2,3,4,0,6,7,8,5),
    (1,2,3,4,0,6,5,8,7), (1,2,3,0,5,6,4,8,7),
    (1,2,0,4,5,3,7,8,6), (1,2,0,4,3,6,5,8,7),
]


def extend(rows):
    choices = [tuple(k for k in D if all(row[j] != k for row in rows)) for j in D]
    choices[0] = (len(rows),)
    def visit(row, used):
        if len(row) == 9:
            yield tuple(row)
            return
        for k in choices[len(row)]:
            if k not in used:
                yield from visit(row + [k], used | {k})
    yield from visit([],set())


def witness(rows):
    """The two remaining rows induce a 2-regular column-symbol graph."""
    unused = [(j,k) for j in D for k in D if all(row[j] != k for row in rows)]
    paths = {}
    for start in unused:
        queue = deque([(start,[])])
        seen = {start}
        while queue:
            v,path = queue.popleft()
            if len(path) % 2:
                paths[start,v] = path
            for w in unused:
                if w not in seen and (w[0] == v[0] or w[1] == v[1]):
                    seen.add(w)
                    queue.append((w,path+[w]))
    def match(cols,syms):
        if len(cols) == 7:
            for c,d in permutations(k for k in D if k not in cols):
                for a,b in permutations(k for k in D if k not in syms):
                    path = paths.get(((d,b),(c,a)))
                    if path:
                        return cols+[c,d], syms+[a,b], path
            return
        for c in D:
            v = rows[len(cols)][c]
            if c not in cols and v not in syms:
                result = match(cols+[c],syms+[v])
                if result:
                    return result
    result = match([],[])
    if not result:
        raise ValueError(rows)
    return result


def vec(values):
    return '['+','.join(map(str,values))+']'


def emit_family(idx,rows):
    values = list(extend(rows))
    names = []
    out = [f'namespace Family{idx}',
           'def fixedRows : List V := ['+',\n  '.join(map(vec,rows))+']',
           'def six (i : Fin 6) : D → D := get (fixedRows[i.val]?.getD [])']
    for i,v in enumerate(values):
        cols,syms,path = witness(rows+[v])
        name = f'entry{i}'
        out += [f'private def {name} : V × Cert :=',
                f'  ({vec(v)}, ⟨{vec(cols)}, {vec(syms)}, {vec(["("+str(a)+","+str(b)+")" for a,b in path])}⟩)']
        names.append(name)
    out += ['def table : List (V × Cert) := '+vec(names),
            'theorem allPrefixes (P : Prefix) (rInj : ∀ i, OneToOne (P i))',
            '    (cInj : ∀ j i k, P i j = P k j → i = k) (norm : P 6 0 = 6)',
            '    (rows : ∀ i j, P (embed i) j = six i j) : ∃ e, Walk P e true e :=',
            '  family_sound six table (by decide) (by decide) P rInj cInj norm rows',
            '#print axioms allPrefixes',f'end Family{idx}']
    print(idx,len(values),flush=True)
    return out


def main():
    out = ['import LatinSquareOrderNineFamilies','namespace OrderNinePrefix.Families',
           'set_option maxRecDepth 100000','set_option maxHeartbeats 10000000']
    for idx,marked in enumerate(MARKED):
        rows = [D,marked]
        while len(rows) < 6:
            rows.append(next(extend(rows)))
        out += emit_family(idx,rows)
    out.append('end OrderNinePrefix.Families')
    Path(__file__).with_name('LatinSquareOrderNineMarked.lean').write_text('\n'.join(out)+'\n')


if __name__ == '__main__':
    main()
