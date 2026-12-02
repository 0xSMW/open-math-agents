import LatinSquareOrderNineCyclicPrefix

/-! A partial exhaustion at order nine. The first six rows are fixed to
i+j mod 9 and the seventh row starts with 6. -/

namespace OrderNinePrefix.SixRows

abbrev Digit := Fin 9

def cols : List Digit := [0,1,2,3,4,5,6,7,8]

def choices (j : Digit) : List Digit :=
  if j = 0 then [6] else [j+6, j+7, j+8]

def extend : List Digit → List (List Digit)
  | [] => [[]]
  | j :: js => (extend js).flatMap fun rest =>
    ((choices j).filter fun v => !(rest.contains v)).map (fun v => v :: rest)

theorem complete (p : Digit → Digit) (inj : OneToOne p)
    (allowed : ∀ j, p j ∈ choices j) :
    ∀ js : List Digit, js.Nodup → js.map p ∈ extend js := by
  intro js
  induction js with
  | nil => simp [extend]
  | cons j js ih =>
    intro hd
    have hd' := List.nodup_cons.mp hd
    have unused : p j ∉ js.map p := by
      intro h
      obtain ⟨k,hk,eqn⟩ := List.mem_map.mp h
      exact hd'.1 (inj _ _ eqn ▸ hk)
    simp only [extend, List.map_cons, List.mem_flatMap, List.mem_map, List.mem_filter]
    refine ⟨js.map p, ih hd'.2, p j, ⟨allowed j, ?_⟩, rfl⟩
    simpa using unused

def lookup (values : List Digit) (j : Digit) : Digit := values[j.val]?.getD 0

def sevenRows (values : List Digit) (i : Fin 7) (j : Digit) : Digit :=
  if i.val = 6 then lookup values j else row i + j

private theorem lookupCols (p : Digit → Digit) (j : Digit) : lookup (cols.map p) j = p j := by
  obtain ⟨v,hv⟩ := j
  have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 := by omega
  rcases h with h|h|h|h|h|h|h|h|h <;> subst v <;> rfl

private theorem choicesOfLatin (mat : Digit → Digit → Digit)
    (col : ∀ j, OneToOne (fun i => mat i j)) (first : mat 6 0 = 6)
    (fixedRows : ∀ i : Fin 6, ∀ j, mat ⟨i.val,by omega⟩ j = (⟨i.val,by omega⟩ : Digit) + j) :
    ∀ j, mat 6 j ∈ choices j := by
  have numeric : ∀ (j v : Digit), j ≠ 0 →
      (∀ i : Fin 6, v ≠ (⟨i.val,by omega⟩ : Digit) + j) → v ∈ choices j := by decide
  intro j
  by_cases hj : j = 0
  · simp [hj,first,choices]
  · apply numeric _ _ hj
    intro i h
    have hi := col j 6 ⟨i.val,by omega⟩ (h.trans (fixedRows i j).symm)
    have hn := congrArg Fin.val hi
    change 6 = i.val at hn
    omega

-- Finite certificate table obtained by a search on permutations.
private def values0 : List Digit := [6,0,8,1,2,3,4,5,7]
private theorem cert0 : ∃ start, Walk (sevenRows values0) start true start := by
  let P := sevenRows values0
  have rainbow : Rainbow P (5,4) (8,6) :=
    ⟨by decide, by decide, lookup [0,1,3,4,6,7,2,5,8], lookup [0,2,5,7,1,3,8,4,6],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (8,6) (7,6) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step1 : Incident P (7,6) (7,4) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step2 : Incident P (7,4) (5,4) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  exact ⟨(5,4), (((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2⟩

private def values1 : List Digit := [6,0,8,1,2,3,5,4,7]
private theorem cert1 : ∃ start, Walk (sevenRows values1) start true start := by
  let P := sevenRows values1
  have rainbow : Rainbow P (4,1) (6,4) :=
    ⟨by decide, by decide, lookup [0,1,3,5,2,7,8,4,6], lookup [0,2,5,8,6,3,7,1,4],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (6,4) (6,3) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step1 : Incident P (6,3) (4,3) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step2 : Incident P (4,3) (4,1) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  exact ⟨(4,1), (((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2⟩

private def values2 : List Digit := [6,0,8,1,2,4,3,5,7]
private theorem cert2 : ∃ start, Walk (sevenRows values2) start true start := by
  let P := sevenRows values2
  have rainbow : Rainbow P (6,4) (8,6) :=
    ⟨by decide, by decide, lookup [0,1,5,2,4,7,3,6,8], lookup [0,2,7,5,8,3,1,4,6],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (8,6) (7,6) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step1 : Incident P (7,6) (7,4) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step2 : Incident P (7,4) (6,4) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  exact ⟨(6,4), (((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2⟩

private def values3 : List Digit := [6,0,8,1,3,2,4,5,7]
private theorem cert3 : ∃ start, Walk (sevenRows values3) start true start := by
  let P := sevenRows values3
  have rainbow : Rainbow P (5,4) (8,6) :=
    ⟨by decide, by decide, lookup [0,1,3,4,6,7,2,5,8], lookup [0,2,5,7,1,3,8,4,6],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (8,6) (7,6) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step1 : Incident P (7,6) (7,4) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step2 : Incident P (7,4) (5,4) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  exact ⟨(5,4), (((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2⟩

private def values4 : List Digit := [6,0,8,1,3,2,5,4,7]
private theorem cert4 : ∃ start, Walk (sevenRows values4) start true start := by
  let P := sevenRows values4
  have rainbow : Rainbow P (2,0) (4,2) :=
    ⟨by decide, by decide, lookup [6,7,5,0,1,8,3,2,4], lookup [6,8,7,3,5,4,1,0,2],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (4,2) (3,2) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step1 : Incident P (3,2) (3,0) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step2 : Incident P (3,0) (2,0) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  exact ⟨(2,0), (((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2⟩

private def values5 : List Digit := [6,0,8,2,1,3,4,5,7]
private theorem cert5 : ∃ start, Walk (sevenRows values5) start true start := by
  let P := sevenRows values5
  have rainbow : Rainbow P (5,4) (8,6) :=
    ⟨by decide, by decide, lookup [0,1,3,4,6,7,2,5,8], lookup [0,2,5,7,1,3,8,4,6],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (8,6) (7,6) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step1 : Incident P (7,6) (7,4) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step2 : Incident P (7,4) (5,4) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  exact ⟨(5,4), (((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2⟩

private def values6 : List Digit := [6,0,8,2,1,3,5,4,7]
private theorem cert6 : ∃ start, Walk (sevenRows values6) start true start := by
  let P := sevenRows values6
  have rainbow : Rainbow P (4,2) (6,4) :=
    ⟨by decide, by decide, lookup [0,7,8,2,3,1,5,4,6], lookup [0,8,1,5,7,6,3,2,4],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (6,4) (5,4) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step1 : Incident P (5,4) (5,2) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step2 : Incident P (5,2) (4,2) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  exact ⟨(4,2), (((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2⟩

private def values7 : List Digit := [6,0,8,2,1,4,3,5,7]
private theorem cert7 : ∃ start, Walk (sevenRows values7) start true start := by
  let P := sevenRows values7
  have rainbow : Rainbow P (6,4) (8,6) :=
    ⟨by decide, by decide, lookup [1,2,0,4,5,3,7,6,8], lookup [1,3,2,7,0,8,5,4,6],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (8,6) (7,6) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step1 : Incident P (7,6) (7,4) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step2 : Incident P (7,4) (6,4) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  exact ⟨(6,4), (((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2⟩

private def values8 : List Digit := [6,7,8,0,1,2,3,4,5]
private theorem cert8 : ∃ start, Walk (sevenRows values8) start true start := by
  let P := sevenRows values8
  have rainbow : Rainbow P (7,5) (8,7) :=
    ⟨by decide, by decide, lookup [0,1,2,3,4,5,6,7,8], lookup [0,2,4,6,8,1,3,5,7],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (8,7) (8,6) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step1 : Incident P (8,6) (7,6) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step2 : Incident P (7,6) (7,5) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  exact ⟨(7,5), (((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2⟩

private def values9 : List Digit := [6,8,0,1,2,3,4,5,7]
private theorem cert9 : ∃ start, Walk (sevenRows values9) start true start := by
  let P := sevenRows values9
  have rainbow : Rainbow P (2,1) (8,5) :=
    ⟨by decide, by decide, lookup [0,1,4,5,3,7,6,2,8], lookup [0,2,6,8,7,3,4,1,5],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (8,5) (6,5) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step1 : Incident P (6,5) (6,3) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step2 : Incident P (6,3) (4,3) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step3 : Incident P (4,3) (4,1) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step4 : Incident P (4,1) (2,1) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  exact ⟨(2,1), (((((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2).incident step3).incident step4⟩

private def values10 : List Digit := [6,8,0,1,2,3,5,4,7]
private theorem cert10 : ∃ start, Walk (sevenRows values10) start true start := by
  let P := sevenRows values10
  have rainbow : Rainbow P (4,1) (6,4) :=
    ⟨by decide, by decide, lookup [0,1,3,5,2,7,8,4,6], lookup [0,2,5,8,6,3,7,1,4],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (6,4) (6,3) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step1 : Incident P (6,3) (4,3) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step2 : Incident P (4,3) (4,1) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  exact ⟨(4,1), (((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2⟩

private def values11 : List Digit := [6,8,0,1,2,4,3,5,7]
private theorem cert11 : ∃ start, Walk (sevenRows values11) start true start := by
  let P := sevenRows values11
  have rainbow : Rainbow P (6,4) (8,6) :=
    ⟨by decide, by decide, lookup [0,1,5,2,4,7,3,6,8], lookup [0,2,7,5,8,3,1,4,6],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (8,6) (7,6) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step1 : Incident P (7,6) (7,4) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step2 : Incident P (7,4) (6,4) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  exact ⟨(6,4), (((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2⟩

private def values12 : List Digit := [6,8,0,1,3,2,4,5,7]
private theorem cert12 : ∃ start, Walk (sevenRows values12) start true start := by
  let P := sevenRows values12
  have rainbow : Rainbow P (1,7) (3,2) :=
    ⟨by decide, by decide, lookup [0,2,4,5,6,8,7,1,3], lookup [0,3,6,8,1,4,5,7,2],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (3,2) (3,0) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step1 : Incident P (3,0) (1,0) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step2 : Incident P (1,0) (1,7) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  exact ⟨(1,7), (((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2⟩

private def values13 : List Digit := [6,8,0,1,3,2,5,4,7]
private theorem cert13 : ∃ start, Walk (sevenRows values13) start true start := by
  let P := sevenRows values13
  have rainbow : Rainbow P (2,8) (4,2) :=
    ⟨by decide, by decide, lookup [0,3,5,7,8,1,6,2,4], lookup [0,4,7,1,3,6,5,8,2],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (4,2) (4,1) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step1 : Incident P (4,1) (2,1) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step2 : Incident P (2,1) (2,8) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  exact ⟨(2,8), (((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2⟩

private def values14 : List Digit := [6,8,0,2,1,3,4,5,7]
private theorem cert14 : ∃ start, Walk (sevenRows values14) start true start := by
  let P := sevenRows values14
  have rainbow : Rainbow P (4,3) (8,5) :=
    ⟨by decide, by decide, lookup [0,1,5,7,2,3,6,4,8], lookup [0,2,7,1,6,8,4,3,5],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (8,5) (6,5) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step1 : Incident P (6,5) (6,3) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step2 : Incident P (6,3) (4,3) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  exact ⟨(4,3), (((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2⟩

private def values15 : List Digit := [6,8,0,2,1,3,5,4,7]
private theorem cert15 : ∃ start, Walk (sevenRows values15) start true start := by
  let P := sevenRows values15
  have rainbow : Rainbow P (1,7) (3,1) :=
    ⟨by decide, by decide, lookup [0,2,4,5,7,8,6,1,3], lookup [0,3,6,8,2,4,5,7,1],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (3,1) (3,0) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step1 : Incident P (3,0) (1,0) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step2 : Incident P (1,0) (1,7) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  exact ⟨(1,7), (((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2⟩

private def values16 : List Digit := [6,8,0,2,1,4,3,5,7]
private theorem cert16 : ∃ start, Walk (sevenRows values16) start true start := by
  let P := sevenRows values16
  have rainbow : Rainbow P (6,4) (8,6) :=
    ⟨by decide, by decide, lookup [0,2,3,4,7,5,1,6,8], lookup [0,3,5,7,2,1,8,4,6],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (8,6) (7,6) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step1 : Incident P (7,6) (7,4) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step2 : Incident P (7,4) (6,4) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  exact ⟨(6,4), (((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2⟩

private def values17 : List Digit := [6,8,1,0,2,3,4,5,7]
private theorem cert17 : ∃ start, Walk (sevenRows values17) start true start := by
  let P := sevenRows values17
  have rainbow : Rainbow P (4,3) (8,5) :=
    ⟨by decide, by decide, lookup [0,1,5,7,2,3,6,4,8], lookup [0,2,7,1,6,8,4,3,5],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (8,5) (6,5) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step1 : Incident P (6,5) (6,3) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step2 : Incident P (6,3) (4,3) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  exact ⟨(4,3), (((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2⟩

private def values18 : List Digit := [6,8,1,0,2,3,5,4,7]
private theorem cert18 : ∃ start, Walk (sevenRows values18) start true start := by
  let P := sevenRows values18
  have rainbow : Rainbow P (4,1) (6,4) :=
    ⟨by decide, by decide, lookup [0,1,3,5,2,7,8,4,6], lookup [0,2,5,8,6,3,7,1,4],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (6,4) (6,3) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step1 : Incident P (6,3) (4,3) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step2 : Incident P (4,3) (4,1) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  exact ⟨(4,1), (((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2⟩

private def values19 : List Digit := [6,8,1,0,2,4,3,5,7]
private theorem cert19 : ∃ start, Walk (sevenRows values19) start true start := by
  let P := sevenRows values19
  have rainbow : Rainbow P (3,1) (5,3) :=
    ⟨by decide, by decide, lookup [0,1,6,4,2,8,7,3,5], lookup [0,2,8,7,6,4,5,1,3],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (5,3) (4,3) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step1 : Incident P (4,3) (4,1) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step2 : Incident P (4,1) (3,1) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  exact ⟨(3,1), (((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2⟩

private def values20 : List Digit := [6,8,1,0,3,2,4,5,7]
private theorem cert20 : ∃ start, Walk (sevenRows values20) start true start := by
  let P := sevenRows values20
  have rainbow : Rainbow P (5,3) (8,5) :=
    ⟨by decide, by decide, lookup [0,3,6,4,7,1,2,5,8], lookup [0,4,8,7,2,6,1,3,5],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (8,5) (6,5) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step1 : Incident P (6,5) (6,3) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step2 : Incident P (6,3) (5,3) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  exact ⟨(5,3), (((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2⟩

private def values21 : List Digit := [6,8,1,0,3,2,5,4,7]
private theorem cert21 : ∃ start, Walk (sevenRows values21) start true start := by
  let P := sevenRows values21
  have rainbow : Rainbow P (0,7) (2,0) :=
    ⟨by decide, by decide, lookup [4,5,3,7,8,6,1,0,2], lookup [4,6,5,1,3,2,8,7,0],
     by unfold OneToOne; decide, by unfold OneToOne; decide, rfl, rfl, by decide⟩
  have step0 : Incident P (2,0) (1,0) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  have step1 : Incident P (1,0) (1,7) :=
    ⟨by decide, by decide, by decide, Or.inl rfl⟩
  have step2 : Incident P (1,7) (0,7) :=
    ⟨by decide, by decide, by decide, Or.inr rfl⟩
  exact ⟨(0,7), (((Walk.startAt.rainbow rainbow).incident step0).incident step1).incident step2⟩

private def reps : List (List Digit) := [values0, values1, values2, values3, values4, values5, values6, values7, values8, values9, values10, values11, values12, values13, values14, values15, values16, values17, values18, values19, values20, values21]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem enumerated : ∀ r ∈ extend cols, r ∈ reps := by decide
private theorem table (r : List Digit) (hr : r ∈ reps) :
    ∃ start, Walk (sevenRows r) start true start := by
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9
  · exact cert10
  · exact cert11
  · exact cert12
  · exact cert13
  · exact cert14
  · exact cert15
  · exact cert16
  · exact cert17
  · exact cert18
  · exact cert19
  · exact cert20
  · exact cert21

/-- All normalized completions of the fixed six cyclic rows have a transversal. -/
theorem sixCyclicRowsTransversal (mat : Digit → Digit → Digit)
    (rowInj : ∀ i, OneToOne (mat i))
    (colInj : ∀ j, OneToOne (fun i => mat i j))
    (covers : ∀ j k, ∃ i, mat i j = k)
    (first : mat 6 0 = 6)
    (fixedRows : ∀ i : Fin 6, ∀ j, mat ⟨i.val,by omega⟩ j = (⟨i.val,by omega⟩ : Digit) + j) :
    HasTransversal mat := by
  let p := mat 6
  have mem := complete p (rowInj 6) (choicesOfLatin mat colInj first fixedRows) cols (by decide)
  obtain ⟨start,walk⟩ := table _ (enumerated _ mem)
  have prefixEq : sevenRows (cols.map p) = (fun i => mat (row i)) := by
    funext i j
    by_cases h : i.val = 6
    · have eqn : row i = 6 := Fin.ext h
      simp [sevenRows,h,lookupCols,p,eqn]
    · have bound : i.val < 6 := by omega
      exact (if_neg h).trans (fixedRows ⟨i.val,bound⟩ j).symm
  rw [prefixEq] at walk
  exact transversalOfWalk mat walk rowInj covers

private def exchange (k i : Digit) : Digit :=
  if i = 6 then k else if i = k then 6 else i

private theorem twice : ∀ k i, exchange k (exchange k i) = i := by decide

/-- Row normalization is unnecessary: the row containing 6 in column 0 may
be moved to position 6 without changing the first six rows. -/
theorem allSixCyclicRowsTransversal (mat : Digit → Digit → Digit)
    (rowInj : ∀ i, OneToOne (mat i)) (colInj : ∀ j, OneToOne (fun i => mat i j))
    (covers : ∀ j k, ∃ i, mat i j = k)
    (fixedRows : ∀ i : Fin 6, ∀ j, mat ⟨i.val,by omega⟩ j = (⟨i.val,by omega⟩ : Digit) + j) :
    HasTransversal mat := by
  obtain ⟨k,hk⟩ := covers 0 6
  have large : 6 ≤ k.val := by
    apply Classical.byContradiction
    intro h
    have small : k.val < 6 := by omega
    have eqn := (fixedRows ⟨k.val,small⟩ 0).symm.trans hk
    have eqv := congrArg Fin.val eqn
    simp at eqv
    omega
  have inj : OneToOne (exchange k) := by
    intro i j he
    simpa only [twice] using congrArg (exchange k) he
  let M i := mat (exchange k i)
  obtain ⟨s,hs,ht⟩ := sixCyclicRowsTransversal M
    (fun i => rowInj _) (fun j a b h => inj _ _ (colInj j _ _ h))
    (fun j v => by obtain ⟨i,hi⟩ := covers j v; exact ⟨exchange k i,by simpa [M,twice] using hi⟩)
    (by simpa [M,exchange] using hk) (by
      intro i j
      have h₆ : (⟨i.val,by omega⟩ : Digit) ≠ 6 := by
        intro he
        have := congrArg Fin.val he
        change i.val = 6 at this
        omega
      have hk' : (⟨i.val,by omega⟩ : Digit) ≠ k := by
        intro he
        have := congrArg Fin.val he
        change i.val = k.val at this
        omega
      simpa [M,exchange,h₆,hk'] using fixedRows i j)
  refine ⟨fun i => s (exchange k i), fun _ _ h => inj _ _ (hs _ _ h), ?_⟩
  intro i j h
  apply inj _ _
  apply ht
  simpa only [M,twice] using h

#print axioms allSixCyclicRowsTransversal

end OrderNinePrefix.SixRows
