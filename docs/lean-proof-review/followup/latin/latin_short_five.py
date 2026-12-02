"""Generate kernel-checkable batches for the five-row family with marked type (3,3,3)."""
from pathlib import Path
from latin_family_tables import D, MARKED, emit_family, extend, vec

ROOT = Path(__file__).parent
NS = 'OrderNinePrefix.Families.ShortFive'
opts = ['set_option maxRecDepth 100000','set_option maxHeartbeats 10000000']
def save(module,imports,lines):
    (ROOT/(module+'.lean')).write_text('\n'.join(['import '+i for i in imports]+['',f'namespace {NS}']+opts+lines+[f'end {NS}'])+'\n')

rows=[D,MARKED[6]]
while len(rows) < 5:
    rows.append(next(extend(rows)))
six=list(extend(rows))
save('LatinShortFiveBase',['LatinSquareOrderNineFive'],[
    'def fixedRows : List V := '+vec(map(vec,rows)),
    'def five (i : Fin 5) : D → D := get (fixedRows[i.val]?.getD [])'])
groups=[]
for offset in range(0,len(six),8):
    group = offset//8
    mod = f'LatinShortFiveBatch{group:02}'
    lines=[]
    groupRows=six[offset:offset+8]
    for idx,row in enumerate(groupRows,offset):
        section=emit_family(idx,rows+[row])
        start=section.index('def six (i : Fin 6) : D → D := get (fixedRows[i.val]?.getD [])')
        section[1:start+1]=[f'def sixth : V := {vec(row)}','def six : Six := append5 five sixth']
        lines.extend(section)
    lines.append(f'def group{group} : List V := '+vec([f'Family{i}.sixth' for i in range(offset,offset+len(groupRows))]))
    lines.append(f'theorem good{group} : ∀ v ∈ group{group}, GoodSix (append5 five v) := by')
    lines.append('  intro v h')
    lines.append(f'  simp only [group{group},List.mem_cons,List.not_mem_nil,or_false] at h')
    lines.append('  rcases h with '+'|'.join(['rfl']*len(groupRows)))
    lines.extend(f'  · exact Family{i}.allPrefixes' for i in range(offset,offset+len(groupRows)))
    save(mod,['LatinShortFiveBase'],lines)
    groups.append((group,mod))
all_sixths = ' ++ ('.join(f'group{g}' for g, _ in groups) + ')' * (len(groups) - 1)
lines=['def allSixths : List V := '+all_sixths,
       'theorem canonicalShortFive (P : Prefix) (rInj : ∀ i, OneToOne (P i))',
       '    (cInj : ∀ j i k, P i j = P k j → i = k) (norm5 : P 5 0 = 5) (norm6 : P 6 0 = 6)',
       '    (rows : ∀ i j, P (embed5 i) j = five i j) : ∃ e, Walk P e true e := by',
       '  apply five_sound five allSixths (by decide) _ P rInj cInj norm5 norm6 rows',
       '  intro v h','  simp only [allSixths,List.mem_append] at h',
       '  rcases h with '+ '|'.join(['h']*len(groups))]
lines += [f'  · exact good{g} v h' for g,_ in groups]+['#print axioms canonicalShortFive']
save('LatinShortFiveAll',[m for _,m in groups],lines)
