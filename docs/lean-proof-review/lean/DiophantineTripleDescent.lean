import Std

/-!
# Lower-conjugate descent for integral Diophantine triples

This file proves the Euler gap (Lemma 1) and quantitative finite descent (Theorem 4)
from He, Togbé, and Ziegler, *There is no Diophantine quintuple*, arXiv:1610.04020.
The `boundedPathNat` adapter takes the three natural-square witnesses obtained from
the tuple predicate. No quintuple exclusion theorem is assumed.
-/

namespace Quintuple
def plus (a b c r s t : Int) := a+b+c+2*a*b*c+2*r*s*t
def minus (a b c r s t : Int) := a+b+c+2*a*b*c-2*r*s*t

theorem product (a b c r s t : Int) (hr : r*r = a*b+1) (hs : s*s = a*c+1)
    (ht : t*t = b*c+1) :
    minus a b c r s t * plus a b c r s t =
      (c-a-b-2*r)*(c-a-b+2*r) := by
  unfold minus plus
  grind

theorem square (a b c r s t : Int) (hr : r*r = a*b+1) (hs : s*s = a*c+1)
    (ht : t*t = b*c+1) :
    b * minus a b c r s t + 1 = (r*t-b*s)*(r*t-b*s) := by
  unfold minus
  grind

private theorem sq_strict (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x*x < y*y) : x < y := by
  by_cases hle : y ≤ x
  · exfalso
    have := Int.mul_le_mul_of_nonneg_left hle hy
    have := Int.mul_le_mul_of_nonneg_right hle hx
    omega
  · omega

theorem descent_bound (a b c r s t : Int) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hr : r*r = a*b+1) (hs : s*s = a*c+1) (ht : t*t = b*c+1) :
    c = a+b+2*r ∨ (0 < minus a b c r s t ∧ 4*a*b*minus a b c r s t < c) := by
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hbr := square a b c r s t hr hs ht
  have hn : 0 ≤ minus a b c r s t := by
    by_cases h : 0 ≤ minus a b c r s t
    · exact h
    · exfalso
      have h' : minus a b c r s t ≤ -1 := by omega
      have := Int.mul_le_mul_of_nonneg_left h' (Int.le_of_lt hb)
      have hsq : 0 ≤ (r*t-b*s)*(r*t-b*s) := by simpa [Int.pow_succ] using Int.sq_nonneg (r*t-b*s)
      simp at *
      omega
  have hp := product a b c r s t hr hs ht
  have har : a < r := by
    apply sq_strict _ _ (by omega) hr0
    have := Int.mul_lt_mul_of_pos_left hab ha
    omega
  by_cases hz : minus a b c r s t = 0
  · left
    rw [hz, Int.zero_mul] at hp
    have := Int.mul_eq_zero.mp hp.symm
    omega
  · right
    have habp := Int.mul_pos ha hb
    have hacp := Int.mul_pos ha hc
    have hbcp := Int.mul_pos hb hc
    have hbig : a*b*c < r*s*t := by
      apply sq_strict _ _ (Int.le_of_lt (Int.mul_pos habp hc)) (Int.mul_nonneg (Int.mul_nonneg hr0 hs0) ht0)
      have h : (a*b)*(a*c)*(b*c) < (a*b+1)*(a*c+1)*(b*c+1) := by
        have hp := Int.mul_pos habp hacp
        have hq := Int.mul_pos hacp hbcp
        have hu := Int.mul_pos habp hbcp
        grind only
      have hleft : (a*b*c)*(a*b*c) = (a*b)*(a*c)*(b*c) := by grind only
      have hright : (r*s*t)*(r*s*t) = (r*r)*(s*s)*(t*t) := by grind only
      rwa [hleft, hright, hr, hs, ht]
    have hplus : 4*a*b*c < plus a b c r s t := by
      unfold plus
      grind
    have hsmall : (c-a-b-2*r)*(c-a-b+2*r) < c*c := by
      have h : 0 < (a+b)*(2*c-a-b) := Int.mul_pos (by omega) (by omega)
      have := Int.mul_nonneg hr0 hr0
      grind
    have h1 : 1 ≤ minus a b c r s t := by omega
    have hle := Int.mul_lt_mul_of_pos_left hplus (show 0 < minus a b c r s t by omega)
    have hh : (4*a*b*minus a b c r s t)*c < c*c := by grind only
    exact ⟨by omega, Int.lt_of_mul_lt_mul_right hh (by omega)⟩

theorem gap (a b c r s t : Int) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hr : r*r = a*b+1) (hs : s*s = a*c+1) (ht : t*t = b*c+1) :
    c = a+b+2*r ∨ 4*a*b < c := by
  rcases descent_bound a b c r s t ha hab hbc hr0 hs0 ht0 hr hs ht with h | ⟨hm, h⟩
  · exact Or.inl h
  · right
    have habp := Int.mul_pos (Int.mul_pos (by decide : (0:Int) < 4) ha) (show 0 < b by omega)
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ minus a b c r s t by omega) (Int.le_of_lt habp)
    omega

/-- Ordered triple with chosen nonnegative square roots of the three pair products plus one. -/
structure Triple where
  a : Int
  b : Int
  c : Int
  r : Int
  s : Int
  t : Int
  ha : 0 < a
  hab : a < b
  hbc : b < c
  hr0 : 0 ≤ r
  hs0 : 0 ≤ s
  ht0 : 0 ≤ t
  hr : r*r = a*b+1
  hs : s*s = a*c+1
  ht : t*t = b*c+1

def Triple.lower (u : Triple) := minus u.a u.b u.c u.r u.s u.t

/-- Delete the largest entry, insert the lower conjugate extension, and sort. -/
def Child (u v : Triple) : Prop :=
  (v.a = u.lower ∧ v.b = u.a ∧ v.c = u.b) ∨
  (v.a = u.a ∧ v.b = u.lower ∧ v.c = u.b) ∨
  (v.a = u.a ∧ v.b = u.b ∧ v.c = u.lower)

/-- Existence of a finite sequence of lower conjugate steps ending at an Euler triple. -/
inductive ReachesEuler : Triple → Prop where
  | stop (u : Triple) (h : u.c = u.a+u.b+2*u.r) : ReachesEuler u
  | step (u v : Triple) (h : Child u v) (tail : ReachesEuler v) : ReachesEuler u

private theorem pos_not_square_succ (a x : Int) (ha : 0 < a) (hx : 0 ≤ x) :
    x*x ≠ a*a+1 := by
  intro he
  have hax := sq_strict a x (by omega) hx (by omega)
  have h := Int.mul_self_le_mul_self (show 0 ≤ a+1 by omega) (show a+1 ≤ x by omega)
  grind only

private theorem abs_sq (x : Int) : (x.natAbs : Int)*(x.natAbs : Int) = x*x := by
  cases x <;> simp [Int.natAbs] <;> grind

theorem child_shrinks (u : Triple) (h : u.c ≠ u.a+u.b+2*u.r) :
    ∃ v, Child u v ∧ v.c < u.c ∧ 12*(v.a*v.b*v.c) < u.a*u.b*u.c := by
  rcases u with ⟨a,b,c,r,s,t,ha,hab,hbc,hr0,hs0,ht0,hr,hs,ht⟩
  let m := minus a b c r s t
  change c ≠ a+b+2*r at h
  have ⟨hm, hprod⟩ := (descent_bound a b c r s t ha hab hbc hr0 hs0 ht0 hr hs ht).resolve_left h
  change 0 < m at hm
  change 4*a*b*m < c at hprod
  have hb : 0 < b := by omega
  have hfac := Int.mul_pos (Int.mul_pos (by decide : (0:Int) < 4) ha) hb
  have hmc : m < c := by
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ 4*a*b by omega) (Int.le_of_lt hm)
    omega
  let x : Int := (r*s-a*t).natAbs
  let y : Int := (r*t-b*s).natAbs
  have hx0 : 0 ≤ x := Int.natCast_nonneg _
  have hy0 : 0 ≤ y := Int.natCast_nonneg _
  have hx : x*x = a*m+1 := by
    dsimp [x, m, minus]
    rw [abs_sq]
    grind only
  have hy : y*y = b*m+1 := by
    dsimp [y, m, minus]
    rw [abs_sq]
    grind only
  have hma : m ≠ a := by
    intro he
    exact pos_not_square_succ a x ha hx0 (he ▸ hx)
  have hmb : m ≠ b := by
    intro he
    exact pos_not_square_succ b y hb hy0 (he ▸ hy)
  have har : a < r := by
    apply sq_strict _ _ (by omega) hr0
    have := Int.mul_lt_mul_of_pos_left hab ha
    omega
  have hrr := Int.mul_self_le_mul_self (by decide : 0 ≤ (2:Int)) (show 2 ≤ r by omega)
  have hab3 : 3 ≤ a*b := by omega
  have habp := Int.mul_pos ha hb
  have habm := Int.mul_pos habp hm
  have hshrink : 12*(a*b*m) < a*b*c := by
    have := Int.mul_lt_mul_of_pos_left hprod habp
    have hfour : 0 ≤ 4*(a*b*m) := Int.mul_nonneg (by decide) (Int.le_of_lt habm)
    have := Int.mul_le_mul_of_nonneg_right hab3 hfour
    grind only
  by_cases h1 : m < a
  · refine ⟨⟨m,a,b,x,y,r,hm,h1,hab,hx0,hy0,hr0,?_,?_,hr⟩, Or.inl ⟨rfl,rfl,rfl⟩, hbc, by change 12*(m*a*b) < a*b*c; grind only⟩
    · simpa [Int.mul_comm] using hx
    · simpa [Int.mul_comm] using hy
  · by_cases h2 : m < b
    · refine ⟨⟨a,m,b,x,r,y,ha,by omega,h2,hx0,hr0,hy0,hx,hr,?_⟩, Or.inr (Or.inl ⟨rfl,rfl,rfl⟩), hbc, by change 12*(a*m*b) < a*b*c; grind only⟩
      simpa [Int.mul_comm] using hy
    · exact ⟨⟨a,b,m,r,x,y,ha,hab,by omega,hr0,hx0,hy0,hr,hx,hy⟩, Or.inr (Or.inr ⟨rfl,rfl,rfl⟩), hmc, hshrink⟩

/-- Every ordered integral Diophantine triple descends in finitely many steps to an Euler triple. -/
theorem reachesEuler (u : Triple) : ReachesEuler u := by
  by_cases h : u.c = u.a+u.b+2*u.r
  · exact .stop u h
  · obtain ⟨v, hv, hlt, _⟩ := child_shrinks u h
    exact .step u v hv (reachesEuler v)
termination_by u.c.toNat
decreasing_by
  have := u.ha
  have := u.hab
  have := u.hbc
  omega

/-- An Euler-ending lower-conjugate path of exactly the specified number of steps. -/
inductive PathToEuler : Triple → Nat → Prop where
  | stop (u : Triple) (h : u.c = u.a+u.b+2*u.r) : PathToEuler u 0
  | step (u v : Triple) (h : Child u v) {n : Nat} (tail : PathToEuler v n) :
      PathToEuler u (n+1)

/-- Quantitative version of the finite descent in HTZ section 4 (Theorem 4). -/
theorem boundedPath (u : Triple) : ∃ n : Nat, PathToEuler u n ∧ (12:Int)^n < u.a*u.b*u.c := by
  by_cases h : u.c = u.a+u.b+2*u.r
  · refine ⟨0, .stop u h, ?_⟩
    have ha := u.ha
    have hb := u.hab
    have hc := u.hbc
    have hab := Int.mul_pos ha (show 0 < u.b by omega)
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ u.a*u.b by omega) (show 0 ≤ u.c by omega)
    simp at *
    omega
  · obtain ⟨v, hv, hlt, hshr⟩ := child_shrinks u h
    obtain ⟨n, hn, hnlt⟩ := boundedPath v
    refine ⟨n+1, .step u v hv hn, ?_⟩
    have := Int.mul_lt_mul_of_pos_left hnlt (by decide : (0:Int) < 12)
    rw [Int.pow_succ]
    grind only
termination_by u.c.toNat
decreasing_by
  have := u.ha
  have := u.hab
  have := u.hbc
  omega

/-- Version accepting natural entries and the three square witnesses used by
`DiophantineTuple.IsIntegralDiophantineTuple`. -/
theorem boundedPathNat (a b c : Nat) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (habSq : ∃ r, a*b+1 = r*r) (hacSq : ∃ s, a*c+1 = s*s)
    (hbcSq : ∃ t, b*c+1 = t*t) :
    ∃ (u : Triple) (n : Nat), u.a = (a : Int) ∧ u.b = (b : Int) ∧ u.c = (c : Int) ∧
      PathToEuler u n ∧ (12:Int)^n < (a : Int)*b*c := by
  obtain ⟨r, hr⟩ := habSq
  obtain ⟨s, hs⟩ := hacSq
  obtain ⟨t, ht⟩ := hbcSq
  let u : Triple := ⟨a,b,c,r,s,t,by omega,by omega,by omega,Int.natCast_nonneg _,
    Int.natCast_nonneg _,Int.natCast_nonneg _,
    by exact_mod_cast hr.symm, by exact_mod_cast hs.symm, by exact_mod_cast ht.symm⟩
  obtain ⟨n, hp, hbound⟩ := boundedPath u
  exact ⟨u, n, rfl, rfl, rfl, hp, hbound⟩

end Quintuple
#print axioms Quintuple.gap
#print axioms Quintuple.reachesEuler
#print axioms Quintuple.boundedPath
#print axioms Quintuple.boundedPathNat
