import Engine
namespace Erd1Engine.Tight
open Finset
private theorem expand7_steps : ∀ i : Fin 128, expand 7 i ≤ expand 7 (i.val+1) := by
  decide +kernel

private theorem expand7_mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ 128) :
    expand 7 i ≤ expand 7 j := by
  induction j with
  | zero =>
    have he : i=0 := by omega
    rw [he]
  | succ j ih =>
    by_cases he : i=j+1
    · rw [he]
    · exact (ih (by omega) (by omega)).trans (expand7_steps ⟨j,by omega⟩)

/-- Lower bounds on the four ranks throughout a box of side length s. -/
private def boxOK (s a b c : ℕ) : Bool :=
  let u := a+s-1
  let v := b+s-1
  let w := c+s-1
  let Y := 180-u-v-w
  let X := max c Y
  let V := max b X
  let U := max a V
  decide (128 < U ∨ u < U ∨ v < V ∨ w < X ∨ 180 < U+V+X+Y ∨ u+v+w+w < 180 ∨
    340 < expand 7 U + U + max U (expand 7 V) + V ∨
    323 < expand 7 U + U + expand 7 X + X ∨
      322 ≤ expand 7 U + max (U-2) (expand 7 V) + expand 7 X + max (X-2) (expand 7 Y))

private def octants (p : ℕ → ℕ → ℕ → Bool) :=
  every (fun i => every (fun j => every (p i j) 2) 2) 2

private def boxes : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,a,b,c => boxOK 1 a b c
  | k+1,a,b,c => boxOK (2^(k+1)) a b c ||
      octants (fun i j l => boxes k (a+i*2^k) (b+j*2^k) (c+l*2^k))

private theorem boxes_ok : boxes 8 0 0 0 = true := by decide +kernel

private theorem third_table (u v x y : ℕ) (hu : u ≤ 128) (hvu : v ≤ u)
    (hxv : x ≤ v) (hyx : y ≤ x) (hm : u+v+x+y = 180)
    (hbig : expand 7 u + u + max u (expand 7 v) + v ≤ 340) (hmid : expand 7 u + u + expand 7 x + x ≤ 323) :
    322 ≤ expand 7 u + max (u-2) (expand 7 v) + expand 7 x + max (x-2) (expand 7 y) := by
  have box {s a b c} (ok : boxOK s a b c = true) (ha : a ≤ u ∧ u < a+s)
      (hb : b ≤ v ∧ v < b+s) (hc : c ≤ x ∧ x < c+s) :
      322 ≤ expand 7 u + max (u-2) (expand 7 v) + expand 7 x + max (x-2) (expand 7 y) := by
    let Y := 180-(a+s-1)-(b+s-1)-(c+s-1)
    let X := max c Y
    let V := max b X
    let U := max a V
    have hY : Y ≤ y := by dsimp [Y]; omega
    have hX : X ≤ x := max_le hc.1 (by omega)
    have hV : V ≤ v := max_le hb.1 (by omega)
    have hU : U ≤ u := max_le ha.1 (by omega)
    have eU := expand7_mono hU hu
    have eV := expand7_mono hV (by omega)
    have eX := expand7_mono hX (by omega)
    have eY := expand7_mono hY (by omega)
    unfold boxOK at ok
    have hh := of_decide_eq_true ok
    change 128 < U ∨ a+s-1 < U ∨ b+s-1 < V ∨ c+s-1 < X ∨ 180 < U+V+X+Y ∨
      (a+s-1)+(b+s-1)+(c+s-1)+(c+s-1) < 180 ∨
      340 < expand 7 U + U + max U (expand 7 V) + V ∨
      323 < expand 7 U + U + expand 7 X + X ∨
      322 ≤ expand 7 U + max (U-2) (expand 7 V) + expand 7 X + max (X-2) (expand 7 Y) at hh
    have h₁ := max_le_max hU eV
    have h₂ := max_le_max (Nat.sub_le_sub_right hU 2) eV
    have h₃ := max_le_max (Nat.sub_le_sub_right hX 2) eY
    rcases hh with h | h | h | h | h | h | h | h | h
    · exact False.elim ((Nat.not_lt_of_ge (hU.trans hu)) h)
    · omega
    · omega
    · omega
    · exact False.elim ((Nat.not_lt_of_ge ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hU hV) hX) hY).trans hm.le)) h)
    · omega
    · exact False.elim ((Nat.not_lt_of_ge ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add eU hU) h₁) hV).trans hbig)) h)
    · exact False.elim ((Nat.not_lt_of_ge ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add eU hU) eX) hX).trans hmid)) h)
    · exact h.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add eU h₂) eX) h₃)
  have shift {a z s : ℕ} (h : a ≤ z ∧ z < a+s*2) :
      ∃ i < 2, a+i*s ≤ z ∧ z < a+i*s+s := by
    by_cases hz : z < a+s
    · exact ⟨0,by decide,by simp; omega⟩
    · exact ⟨1,by decide,by simp; omega⟩
  have go (k a b c : ℕ) (ok : boxes k a b c = true)
      (ha : a ≤ u ∧ u < a+2^k) (hb : b ≤ v ∧ v < b+2^k)
      (hc : c ≤ x ∧ x < c+2^k) : 322 ≤ expand 7 u + max (u-2) (expand 7 v) + expand 7 x + max (x-2) (expand 7 y) := by
    induction k generalizing a b c with
    | zero => exact box ok ha hb hc
    | succ k ih =>
      rw [boxes,Bool.or_eq_true] at ok
      obtain ok | ok := ok
      · exact box ok ha hb hc
      rw [pow_succ] at ha hb hc
      obtain ⟨i,hi,hia⟩ := shift ha
      obtain ⟨j,hj,hjb⟩ := shift hb
      obtain ⟨l,hl,hlc⟩ := shift hc
      unfold octants at ok
      exact ih _ _ _ (every_spec (every_spec (every_spec ok hi) hj) hl) hia hjb hlc
  exact go 8 0 0 0 boxes_ok (by constructor <;> omega) (by constructor <;> omega)
    (by constructor <;> omega)

theorem excludes_top_range {a b : ℕ} {C : Finset ℕ}
    (hab : b < a) (hb_lo : 142 ≤ b) (hb_hi : b ≤ 143) (ha_hi : a ≤ 160) (hc : C.card = 7) (hcap : ∀ x ∈ C, x ≤ 141)
    (h : Distinct (insert a (insert b C)) 160) : False := by
  let A := insert a (insert b C)
  have hb : b ∉ C := fun hx => by have := hcap b hx; omega
  have ha : a ∉ insert b C := by
    intro hx
    rcases mem_insert.mp hx with he | hC
    · omega
    · have := hcap a hC; omega
  have hcard : A.card = 9 := by simp [A, card_insert_of_notMem ha, card_insert_of_notMem hb, hc]
  have hsC : C ⊆ A := (subset_insert b C).trans (subset_insert a _)
  have hC : Distinct C 160 := by
    refine ⟨hsC.trans h.1, ?_⟩
    intro S T he
    exact Subtype.ext (congrArg (fun z : (insert a (insert b C)).powerset => z.val) (@h.2
      ⟨S.val,mem_powerset.mpr ((mem_powerset.mp S.property).trans hsC)⟩
      ⟨T.val,mem_powerset.mpr ((mem_powerset.mp T.property).trans hsC)⟩ he))
  obtain ⟨t, ht⟩ := exists_rank h (m := 180) (by change 180 ≤ 2^A.card; rw [hcard]; decide)
  let u := rank C t
  let v := rank C (t-b)
  let x := rank C (t-a)
  let y := rank C (t-a-b)
  have hs (s : ℤ) : rank A s = rank C s + rank C (s-b) + rank C (s-a) + rank C (s-a-b) := by
    simp only [A, rank_insert ha, rank_insert hb, Nat.add_assoc]
  have hsum : u+v+x+y = 180 := (hs t).symm.trans ht
  have eu (s : ℤ) : expand 7 (rank C s) ≤ rank C (s+141) := by
    have hh := growth C 141 hcap (by omega) s
    rwa [hc] at hh
  have er (s z : ℤ) (hz : s+141 ≤ z) : expand 7 (rank C s) ≤ rank C z :=
    (eu s).trans (rank_mono C hz)
  have upper (d : ℕ) : rank C (t+d) + rank C (t+d-b) + rank C (t+d-a) +
      rank C (t+d-a-b) ≤ 180+d := by rw [← hs, ← ht]; exact window h _ _
  have large : expand 7 u + u + max u (expand 7 v) + v ≤ 180+160 := by
    refine Nat.le_trans ?_ (upper 160)
    apply Nat.add_le_add
    · apply Nat.add_le_add
      · exact Nat.add_le_add (er t _ (by omega)) (rank_mono C (by omega))
      · exact max_le (rank_mono C (by omega)) (er (t-b) _ (by omega))
    · exact rank_mono C (by omega)
  have mid : expand 7 u + u + expand 7 x + x ≤ 180+143 := by
    refine Nat.le_trans ?_ (upper 143)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (er t _ (by omega)) (rank_mono C (by omega)))
      (er (t-a) _ (by omega))) (rank_mono C (by omega))
  have slack (s : ℤ) : rank C s - 2 ≤ rank C (s-2) := by
    have hh := window hC (s-2) 2
    rw [show s-2+(2:ℕ)=s by omega] at hh
    omega
  have small : expand 7 u + max (u-2) (expand 7 v) + expand 7 x +
      max (x-2) (expand 7 y) ≤ 180+141 := by
    refine Nat.le_trans ?_ (upper 141)
    apply Nat.add_le_add
    · apply Nat.add_le_add
      · apply Nat.add_le_add (er t _ (by omega))
        apply max_le
        · exact (slack t).trans (rank_mono C (by omega))
        · exact er (t-b) _ (by omega)
      · exact er (t-a) _ (by omega)
    · apply max_le
      · exact (slack (t-a)).trans (rank_mono C (by omega))
      · exact er (t-a-b) _ (by omega)
  have hu : u ≤ 128 := by have hh := rank_le C t; rw [hc] at hh; exact hh
  have ht' := third_table u v x y hu (rank_mono C (by omega)) (rank_mono C (by omega))
    (rank_mono C (by omega)) hsum large mid
  omega

end Erd1Engine.Tight
#print axioms Erd1Engine.Tight.excludes_top_range
