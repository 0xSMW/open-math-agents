import LatinSquareOrderNineFamilies

namespace OrderNinePrefix.Families

abbrev Five := Fin 5 → D → D
def embed5 (i : Fin 5) : Fin 7 := ⟨i.val,by omega⟩

def append5 (S : Five) (v : V) (i : Fin 6) (j : D) : D :=
  if hi : i.val < 5 then S ⟨i.val,hi⟩ j else get v j

def choices5 (S : Five) (j : D) : V :=
  (if j = 0 then [5] else digits).filter (fun k => decide (∀ i, S i j ≠ k))

def extend5 (S : Five) : V → List V
  | [] => [[]]
  | j :: js => (extend5 S js).flatMap fun rest =>
    ((choices5 S j).filter fun v => !(rest.contains v)).map (fun v => v :: rest)

theorem complete5 (S : Five) (p : D → D) (inj : OneToOne p) (allowed : ∀ j, p j ∈ choices5 S j) :
    ∀ js : V, js.Nodup → js.map p ∈ extend5 S js := by
  intro js
  induction js with
  | nil => simp [extend5]
  | cons j js ih =>
    intro hd
    have hd' := List.nodup_cons.mp hd
    have unused : p j ∉ js.map p := by
      intro h
      obtain ⟨k,hk,eqn⟩ := List.mem_map.mp h
      exact hd'.1 (inj _ _ eqn ▸ hk)
    simp only [extend5, List.map_cons, List.mem_flatMap, List.mem_map, List.mem_filter]
    refine ⟨js.map p, ih hd'.2, p j, ⟨allowed j, ?_⟩, rfl⟩
    simpa using unused

def GoodSix (S : Six) : Prop := ∀ (P : Prefix), (∀ i, OneToOne (P i)) →
    (∀ j i k, P i j = P k j → i = k) → P 6 0 = 6 →
    (∀ i j, P (embed i) j = S i j) → ∃ e, Walk P e true e

theorem five_sound (S : Five) (sixths : List V)
    (cover : (extend5 S digits).all (fun v => sixths.contains v) = true)
    (cases : ∀ v ∈ sixths, GoodSix (append5 S v))
    (P : Prefix) (rInj : ∀ i, OneToOne (P i))
    (cInj : ∀ j i k, P i j = P k j → i = k) (norm5 : P 5 0 = 5) (norm6 : P 6 0 = 6)
    (rows : ∀ i j, P (embed5 i) j = S i j) :
    ∃ e, Walk P e true e := by
  let p := P 5
  have mem : digits.map p ∈ extend5 S digits := by
    apply complete5 S p (rInj 5) _ digits (by decide)
    intro j
    apply List.mem_filter.mpr
    constructor
    · split
      next h => simpa [h,p] using norm5
      next => exact (show ∀ k : D, k ∈ digits by decide) _
    · apply decide_eq_true
      intro i hi
      have eqn := cInj j (embed5 i) 5 ((rows i j).trans hi)
      have v := congrArg Fin.val eqn
      change i.val = 5 at v
      omega
  have present := List.contains_iff_mem.mp (List.all_eq_true.mp cover _ mem)
  apply cases _ present P rInj cInj norm6
  intro i j
  unfold append5
  split
  next hi => exact rows ⟨i.val,hi⟩ j
  next hi =>
    have eqn : embed i = 5 := Fin.ext (by change i.val = 5; omega)
    simpa [eqn,p] using (get_digits p j).symm

#print axioms five_sound
end OrderNinePrefix.Families
