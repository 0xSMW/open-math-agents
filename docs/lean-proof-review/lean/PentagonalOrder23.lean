import Lean

/-! Independent Lean-core proof of the order-23 pentagonal arithmetic leaf.
The finite sum of five fibre sizes is expanded into five natural-number summands.
The interval argument adapts the order-25 certificate of @STARDUSTLC666 and @science-prince. -/
namespace Erdos23IntervalCrosscheck

abbrev Row := Array Nat

def atCyclic (a : Row) (i : Nat) := a[i % 5]!

def box (a l u : Row) : Bool := (List.range 5).any fun i =>
  atCyclic a i * atCyclic a (i+1) +
    min (atCyclic u i + atCyclic u (i+1) + atCyclic u (i+3))
      (atCyclic u (i+2) + atCyclic u (i+4)) ≤
    20 + atCyclic l i * atCyclic l (i+1)

def check (a l u : Row) : List Nat → Bool
  | [] => box a l u
  | i :: s => box a l u || ((List.range (u[i]! + 1)).all fun x =>
      check a (l.setIfInBounds i x) (u.setIfInBounds i x) s)

def through (p : Nat → Bool) (n : Nat) := (List.range (n+1)).all p

def slice (m : Nat) :=
  let r := 22-5*m
  through (fun b => through (fun c => through (fun d =>
    let a := #[m,m+b,m+c,m+d,m+(r-b-c-d)]
    check a #[0,0,0,0,0] a [0,1,2,3,4]) (r-b-c)) (r-b)) r


def Good (a t : Row) : Prop := ∃ i, i < 5 ∧
  atCyclic a i * atCyclic a (i+1) +
    min (atCyclic t i + atCyclic t (i+1) + atCyclic t (i+3))
      (atCyclic t (i+2) + atCyclic t (i+4)) ≤
    20 + atCyclic t i * atCyclic t (i+1)

def BoundedBy (x y : Row) : Prop := ∀ i, atCyclic x i ≤ atCyclic y i

theorem box_sound {a l u t : Row} (hb : box a l u = true)
    (hl : BoundedBy l t) (hu : BoundedBy t u) : Good a t := by
  obtain ⟨i, hi, hp⟩ := List.any_eq_true.mp hb
  refine ⟨i, List.mem_range.mp hi, ?_⟩
  have hbound := of_decide_eq_true hp
  have hmul := Nat.mul_le_mul (hl i) (hl (i+1))
  have h0 := hu i
  have h1 := hu (i+1)
  have h2 := hu (i+2)
  have h3 := hu (i+3)
  have h4 := hu (i+4)
  omega

theorem updated (l : Row) (size : l.size = 5) (i j x : Nat) :
    atCyclic (l.setIfInBounds i x) j =
      if i = j % 5 then x else atCyclic l j := by
  have hj : j % 5 < l.size := by omega
  have hj' : j % 5 < (l.setIfInBounds i x).size := by simpa using hj
  simp only [atCyclic, getElem!_pos l (j % 5) hj, getElem!_pos (l.setIfInBounds i x) (j % 5) hj']
  exact Array.getElem_setIfInBounds hj

theorem periodic (t : Row) (i : Nat) : atCyclic t (i % 5) = atCyclic t i := by
  simp [atCyclic]

theorem check_sound (a t : Row) (s : List Nat) : ∀ l u : Row,
    l.size = 5 → u.size = 5 → (∀ i ∈ s, i < 5) →
    check a l u s = true → BoundedBy l t → BoundedBy t u → Good a t := by
  induction s with
  | nil =>
    intro l u _ _ _ h hl hu
    exact box_sound h hl hu
  | cons i s ih =>
    intro l u hsL hsU hs h hl hu
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact box_sound h hl hu
    · have hi := hs i (by simp)
      have hbound := hu i
      have hmem : atCyclic t i ∈ List.range (u[i]! + 1) := by
        apply List.mem_range.mpr
        simpa [atCyclic, Nat.mod_eq_of_lt hi] using Nat.lt_succ_of_le hbound
      apply ih (l.setIfInBounds i (atCyclic t i)) (u.setIfInBounds i (atCyclic t i))
        (by simpa) (by simpa) (fun j hj => hs j (by simp [hj]))
        (List.all_eq_true.mp h _ hmem)
      · intro j
        rw [updated _ hsL]
        split
        next eq => simp [eq, periodic]
        next => exact hl j
      · intro j
        rw [updated _ hsU]
        split
        next eq => simp [eq, periodic]
        next => exact hu j


theorem through_at {p : Nat → Bool} {n x : Nat} (h : through p n = true)
    (hx : x ≤ n) : p x = true := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))

theorem minimum_first (cert : [1,2,3,4].all slice = true) (m b c d e : Nat)
    (hmin : m ≤ b ∧ m ≤ c ∧ m ≤ d ∧ m ≤ e) (total : m+b+c+d+e = 22)
    (t : Row) (bounded : BoundedBy t #[m,b,c,d,e]) :
    Good #[m,b,c,d,e] t := by
  by_cases hz : m = 0
  · subst m
    refine ⟨0, by decide, ?_⟩
    have h0 : atCyclic t 0 ≤ 0 := bounded 0
    have h1 : atCyclic t 1 ≤ b := bounded 1
    have h2 : atCyclic t 2 ≤ c := bounded 2
    have h3 : atCyclic t 3 ≤ d := bounded 3
    have h4 : atCyclic t 4 ≤ e := bounded 4
    change 0 * b + min (atCyclic t 0 + atCyclic t 1 + atCyclic t 3)
      (atCyclic t 2 + atCyclic t 4) ≤ 20 + atCyclic t 0 * atCyclic t 1
    omega
  · have hm : m ∈ [1,2,3,4] := by simp; omega
    have h := List.all_eq_true.mp cert m hm
    have hb := through_at h (show b-m ≤ 22-5*m by omega)
    have hc := through_at hb (show c-m ≤ 22-5*m-(b-m) by omega)
    have hd := through_at hc (show d-m ≤ 22-5*m-(b-m)-(c-m) by omega)
    have e1 : m+(b-m) = b := by omega
    have e2 : m+(c-m) = c := by omega
    have e3 : m+(d-m) = d := by omega
    have e4 : m+(22-5*m-(b-m)-(c-m)-(d-m)) = e := by omega
    change check _ #[0,0,0,0,0] _ [0,1,2,3,4] = true at hd
    rw [e1,e2,e3,e4] at hd
    apply check_sound _ _ _ _ _ (by decide) (by rfl) (by simp) hd _ bounded
    intro i
    have he : i%5 = 0 ∨ i%5 = 1 ∨ i%5 = 2 ∨ i%5 = 3 ∨ i%5 = 4 := by omega
    rcases he with h|h|h|h|h <;> simp [atCyclic,h]


def rotated (a : Fin 5 → Nat) (r : Fin 5) : Row :=
  #[a r, a (r+1), a (r+2), a (r+3), a (r+4)]

theorem coordinate (a : Fin 5 → Nat) (r : Fin 5) (j : Nat) :
    atCyclic (rotated a r) j = a (r + Fin.ofNat 5 j) := by
  have eqcast : Fin.ofNat 5 (j % 5) = Fin.ofNat 5 j := by
    apply Fin.ext
    simp
  rw [← eqcast]
  unfold atCyclic
  have he : j%5 = 0 ∨ j%5 = 1 ∨ j%5 = 2 ∨ j%5 = 3 ∨ j%5 = 4 := by omega
  rcases he with h|h|h|h|h <;> simp [h, rotated]

theorem cyclic_inequality (cert : [1,2,3,4].all slice = true) (a t : Fin 5 → Nat)
    (total : a 0 + a 1 + a 2 + a 3 + a 4 = 22) (bounded : ∀ i, t i ≤ a i) :
    ∃ i, a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) ≤
      20 + t i*t (i+1) := by
  let m := min (a 0) (min (a 1) (min (a 2) (min (a 3) (a 4))))
  have minle (i : Fin 5) : m ≤ a i := by
    have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      have := i.isLt
      apply Or.imp_left (fun eq => Fin.ext eq)
      by_cases hi : i.val = 0
      · exact Or.inl hi
      · right
        have : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
        rcases this with h|h|h|h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    rcases he with h|h|h|h|h <;> subst i <;> dsimp [m] <;> omega
  have rmin : ∃ r : Fin 5, a r = m := by
    have : a 0 = m ∨ a 1 = m ∨ a 2 = m ∨ a 3 = m ∨ a 4 = m := by dsimp [m]; omega
    rcases this with h|h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
  obtain ⟨r, hr⟩ := rmin
  have rotSum : a r + a (r+1) + a (r+2) + a (r+3) + a (r+4) = 22 := by
    have hval : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 := by omega
    rcases hval with h|h|h|h|h
    all_goals
      first | have h' : r = 0 := Fin.ext h
            | have h' : r = 1 := Fin.ext h
            | have h' : r = 2 := Fin.ext h
            | have h' : r = 3 := Fin.ext h
            | have h' : r = 4 := Fin.ext h
      subst r
      dsimp +decide at *
      omega
  have boundRot : BoundedBy (rotated t r) (rotated a r) := by
    intro j
    rw [coordinate,coordinate]
    exact bounded _
  have good := minimum_first cert (a r) (a (r+1)) (a (r+2)) (a (r+3)) (a (r+4))
    (by rw [hr]; exact ⟨minle _,minle _,minle _,minle _⟩) rotSum (rotated t r) boundRot
  change Good (rotated a r) (rotated t r) at good
  obtain ⟨i, _, hi⟩ := good
  refine ⟨r + Fin.ofNat 5 i, ?_⟩
  simp only [coordinate] at hi
  have hadd (k : Nat) : r + Fin.ofNat 5 (i+k) = r + Fin.ofNat 5 i + Fin.ofNat 5 k := by
    apply Fin.ext
    change (r.val + ((i+k)%5))%5 = ((r.val+(i%5))%5+(k%5))%5
    omega
  have h1 : Fin.ofNat 5 1 = (1 : Fin 5) := by decide
  have h2 : Fin.ofNat 5 2 = (2 : Fin 5) := by decide
  have h3 : Fin.ofNat 5 3 = (3 : Fin 5) := by decide
  have h4 : Fin.ofNat 5 4 = (4 : Fin 5) := by decide
  simpa only [hadd,h1,h2,h3,h4] using hi

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem slices : [1,2,3,4].all slice = true := by decide +kernel


/-- The order-23 pentagonal arithmetic leaf, with the five summands written explicitly. -/
theorem pentagonal_order23 (a t : Fin 5 → Nat)
    (total : a 0 + a 1 + a 2 + a 3 + a 4 = 22) (bounded : ∀ i, t i ≤ a i) :
    ∃ i, a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) ≤
      20 + t i*t (i+1) := cyclic_inequality slices a t total bounded

end Erdos23IntervalCrosscheck

#print axioms Erdos23IntervalCrosscheck.pentagonal_order23
