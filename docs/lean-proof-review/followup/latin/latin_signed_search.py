"""Search a seven-row signed constraint graph. Return an odd circuit or a coloring."""
from collections import deque
from itertools import permutations
from latin_family_tables import D, MARKED, extend, vec


def rainbow_edges(rows, unused):
    def visit(cols, syms):
        if len(cols) == 7:
            for a,b in permutations(k for k in D if k not in cols):
                for s,t in permutations(k for k in D if k not in syms):
                    e,f = (a,s),(b,t)
                    if e < f and e in unused and f in unused:
                        yield e,f,tuple(cols+[a,b]),tuple(syms+[s,t])
            return
        r = rows[len(cols)]
        for c in D:
            if c not in cols and r[c] not in syms:
                yield from visit(cols+[c],syms+[r[c]])
    yield from visit([],[])


def signed_search(rows):
    unused={(c,s) for c in D for s in D if all(r[c] != s for r in rows)}
    adj = {e:[] for e in unused}
    for e in adj:
        for f in sorted(unused):
            if e!=f and (e[0]==f[0] or e[1]==f[1]):
                adj[e].append((f,None))

    def reach(src):
        seen={(src,False):[]}
        queue=deque(seen)
        while queue:
            v,b=queue.popleft()
            for dest,witness in adj[v]:
                t=(dest,b ^ (witness is None))
                if t not in seen:
                    seen[t]=seen[v,b]+[(dest,witness)]
                    queue.append(t)
        return seen

    for e in sorted(adj):
        odd=reach(e).get((e,True))
        if odd is not None:
            return 'walk',(e,odd)

    dedup=set()
    for e,f,s,t in rainbow_edges(rows,unused):
        if (e,f) in dedup:
            continue
        dedup.add((e,f))
        paths=reach(f)
        if (e,True) in paths:
            return 'walk',(e,[(f,(s,t))]+paths[e,True])
        if (e,False) not in paths:
            adj[e].append((f,(s,t)))
            adj[f].append((e,(s[:7]+(s[8],s[7]),t[:7]+(t[8],t[7]))))

    colors={}
    for e in sorted(adj):
        if e not in colors:
            for (v,b) in reach(e):
                colors[v]=b
    return 'color',colors


def lean_script(start,path):
    def edge(e):
        return '('+','.join(map(str,e))+')'
    def action(step):
        f,w=step
        if w is None:
            return '.incident '+edge(f)
        s,t=w
        return '.rainbow '+edge(f)+' '+vec(s)+' '+vec(t)
    return edge(start),vec(map(action,path))


if __name__ == '__main__':
    from pathlib import Path
    for m,marked in enumerate(MARKED):
        rows=[D,marked]
        while len(rows)<6:
            rows.append(next(extend(rows)))
        for v in extend(rows):
            prefix=rows+[v]
            kind,answer=signed_search(prefix)
            if kind!='walk':
                raise ValueError(prefix)
            e,path=answer
            if sum(w is not None for _,w in path)<2:
                continue
            start,script=lean_script(e,path)
            print('marked',m,'rainbow steps',sum(w is not None for _,w in path),'total steps',len(path))
            body=['import LatinSquareOrderNineTranscript','namespace OrderNinePrefix.Families.SignedExample',
                  'def rows : List V := '+vec(map(vec,prefix)),
                  'def P (i : Fin 7) : D → D := get (rows[i.val]?.getD [])',
                  'def script : List Action := '+script,
                  f'theorem valid : run P {start} false script = some ({start},true) := by decide',
                  f'theorem odd : Walk P {start} true {start} := run_sound Walk.startAt valid',
                  '#print axioms odd','end OrderNinePrefix.Families.SignedExample']
            Path(__file__).with_name('LatinSquareOrderNineSignedExample.lean').write_text('\n'.join(body)+'\n')
            raise SystemExit
    raise ValueError('No multi-rainbow example')
