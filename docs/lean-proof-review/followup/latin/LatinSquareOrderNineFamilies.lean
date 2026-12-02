import LatinSquareOrderNineCyclicPrefix

namespace OrderNinePrefix.Families

abbrev D := Fin 9
abbrev V := List D
abbrev Six := Fin 6 → D → D
def digits : V := [0,1,2,3,4,5,6,7,8]
def get (v : V) (i : D) : D := v[i.val]?.getD 0

theorem get_digits (p : D → D) (j : D) : get (digits.map p) j = p j := by
  obtain ⟨v,hv⟩ := j
  have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 := by omega
  rcases h with h|h|h|h|h|h|h|h|h <;> subst v <;> rfl

def embed (i : Fin 6) : Fin 7 := ⟨i.val,by omega⟩

def append (S : Six) (v : V) (i : Fin 7) (j : D) : D :=
  if hi : i.val < 6 then S ⟨i.val,hi⟩ j else get v j

def choices (S : Six) (j : D) : V :=
  (if j = 0 then [6] else digits).filter (fun k => decide (∀ i, S i j ≠ k))

def extend (S : Six) : V → List V
  | [] => [[]]
  | j :: js => (extend S js).flatMap fun rest =>
    ((choices S j).filter fun v => !(rest.contains v)).map (fun v => v :: rest)

theorem complete (S : Six) (p : D → D) (inj : OneToOne p) (allowed : ∀ j, p j ∈ choices S j) :
    ∀ js : V, js.Nodup → js.map p ∈ extend S js := by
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

def incident (P : Prefix) (e f : Edge) : Bool :=
  decide (Unused P e) && decide (Unused P f) && decide (e ≠ f) && (e.1 == f.1 || e.2 == f.2)

theorem incident_sound {P e f} (h : incident P e f = true) : Incident P e f := by
  simpa [incident, Incident, and_assoc] using h

/-- A certificate fixes two permutations followed by an odd path of unused cells.
The first seven columns and symbols give the rainbow matching. -/
structure Cert where
  cols : V
  syms : V
  path : List Edge

def ends (P : Prefix) (goal : Edge) (e : Edge) (b : Bool) : List Edge → Bool
  | [] => b && (e == goal)
  | f :: fs => incident P e f && ends P goal f (!b) fs

theorem ends_sound {P goal e b fs} (h : ends P goal e b fs = true)
    (w : Walk P goal b e) : Walk P goal true goal := by
  induction fs generalizing e b with
  | nil =>
    simp [ends] at h
    rcases h with ⟨rfl,rfl⟩
    exact w
  | cons f fs ih =>
    simp only [ends, Bool.and_eq_true] at h
    exact ih h.2 (w.incident (incident_sound h.1))

def check (P : Prefix) (c : Cert) : Bool :=
  let s := get c.cols
  let t := get c.syms
  let e := (s 7,t 7)
  let f := (s 8,t 8)
  decide (∀ i j, s i = s j → i = j) && decide (∀ i j, t i = t j → i = j) &&
    decide (Unused P e) && decide (Unused P f) && decide (∀ i, P i (s (row i)) = t (row i)) &&
    ends P e f false c.path

theorem check_sound (P : Prefix) (c : Cert) (hc : check P c = true) :
    ∃ e, Walk P e true e := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hs,ht⟩,he⟩,hf⟩,hr⟩,hp⟩ := hc
  exact ⟨_,ends_sound hp (Walk.startAt.rainbow ⟨he,hf,_,_,hs,ht,rfl,rfl,hr⟩)⟩

/-- The table is untrusted. Coverage of every normalized seventh row and validity of
every path are independent kernel-checkable Boolean conditions. -/
theorem family_sound (S : Six) (table : List (V × Cert))
    (cover : (extend S digits).all (fun v => (table.map Prod.fst).contains v) = true)
    (certs : table.all (fun x => check (append S x.1) x.2) = true)
    (P : Prefix) (rInj : ∀ i, OneToOne (P i))
    (cInj : ∀ j i k, P i j = P k j → i = k) (norm : P 6 0 = 6)
    (rows : ∀ i j, P (embed i) j = S i j) :
    ∃ e, Walk P e true e := by
  let p := P 6
  have mem : digits.map p ∈ extend S digits := by
    apply complete S p (rInj 6) _ digits (by decide)
    intro j
    apply List.mem_filter.mpr
    constructor
    · split
      next h => simpa [h,p] using norm
      next => exact (show ∀ k : D, k ∈ digits by decide) _
    · apply decide_eq_true
      intro i hi
      have eqn := cInj j (embed i) 6 ((rows i j).trans hi)
      have v := congrArg Fin.val eqn
      change i.val = 6 at v
      omega
  have present := List.all_eq_true.mp cover _ mem
  obtain ⟨⟨v,c⟩,hm,hv⟩ := List.mem_map.mp (List.contains_iff_mem.mp present)
  change v = digits.map p at hv
  subst v
  obtain ⟨e,w⟩ := check_sound _ _ (List.all_eq_true.mp certs _ hm)
  have same : append S (digits.map p) = P := by
    funext i j
    unfold append
    split
    next hi => exact (rows ⟨i.val,hi⟩ j).symm
    next hi =>
      have eqn : i = 6 := Fin.ext (by change i.val = 6; omega)
      simpa [eqn,p] using get_digits p j
  exact ⟨e,same ▸ w⟩

#print axioms family_sound
end OrderNinePrefix.Families
