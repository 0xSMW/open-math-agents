import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace Erd1Replay
open Finset
abbrev Distinct (A : Finset ℕ) (N : ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective
private def rank (A : Finset ℕ) (t : ℤ) : ℕ :=
  ∑ S ∈ A.powerset, if ((S.sum id : ℕ) : ℤ) ≤ t then 1 else 0

private theorem rank_insert {a : ℕ} {A : Finset ℕ} (ha : a ∉ A) (t : ℤ) :
    rank (insert a A) t = rank A t + rank A (t - a) := by
  unfold rank
  rw [sum_powerset_insert ha]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_insert (fun hh => ha (mem_powerset.mp hs hh)), id_eq, Nat.cast_add]
  change (if (a : ℤ) + ↑(s.sum id : ℕ) ≤ t then _ else _) =
    (if ↑(s.sum id : ℕ) ≤ t - ↑a then _ else _)
  split_ifs <;> omega

private theorem rank_mono (A : Finset ℕ) {s t : ℤ} (h : s ≤ t) : rank A s ≤ rank A t := by
  unfold rank
  apply sum_le_sum
  intro S _
  split_ifs <;> omega

private theorem rank_le (A : Finset ℕ) (t : ℤ) : rank A t ≤ 2 ^ A.card := by
  unfold rank
  calc
    _ ≤ ∑ _S ∈ A.powerset, 1 := sum_le_sum fun S _ => by split_ifs <;> omega
    _ = _ := by simp

private def sums (A : Finset ℕ) := A.powerset.image (fun S => ((S.sum id : ℕ) : ℤ))

private theorem rank_count {A : Finset ℕ} {N : ℕ} (h : Distinct A N) (t : ℤ) :
    rank A t = ((sums A).filter (· ≤ t)).card := by
  have inj : Set.InjOn (fun S : Finset ℕ => ((S.sum id : ℕ) : ℤ)) (A.powerset : Set _) := by
    intro S hs T ht he
    change ((S.sum id : ℕ) : ℤ) = ((T.sum id : ℕ) : ℤ) at he
    exact congrArg Subtype.val (@h.2 ⟨S, hs⟩ ⟨T, ht⟩ (Int.ofNat_inj.mp he))
  have hcount (s : Finset ℤ) : (s.filter (· ≤ t)).card =
      ∑ x ∈ s, (if x ≤ t then 1 else 0 : ℕ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      by_cases hxt : x ≤ t <;> simp [filter_insert, hx, hxt, ih, Nat.add_comm]
  rw [hcount]
  unfold rank sums
  rw [sum_image inj]

private theorem window {A : Finset ℕ} {N : ℕ} (h : Distinct A N)
    (t : ℤ) (w : ℕ) : rank A (t+w) ≤ rank A t + w := by
  rw [rank_count h, rank_count h]
  let B := sums A
  have hs : B.filter (· ≤ t+w) ⊆ B.filter (· ≤ t) ∪ Ioc t (t+w) := by
    intro x hx
    obtain ⟨hx, hhi⟩ := mem_filter.mp hx
    by_cases hl : x ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hhi⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  simpa [B] using hh

private theorem exists_rank {A : Finset ℕ} {N : ℕ} (h : Distinct A N)
    {m : ℕ} (hm : m ≤ 2 ^ A.card) : ∃ t : ℤ, rank A t = m := by
  have htotal : rank A (A.sum id : ℕ) = 2 ^ A.card := by
    unfold rank
    have he (s : Finset ℕ) (hs : s ∈ A.powerset) : ((s.sum id : ℕ) : ℤ) ≤ (A.sum id : ℕ) := by
      exact_mod_cast sum_le_sum_of_subset (mem_powerset.mp hs)
    rw [sum_congr rfl (fun s hs => if_pos (he s hs))]
    simp
  have hex : ∃ n : ℕ, m ≤ rank A ((n:ℤ)-1) :=
    ⟨A.sum id+1, by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, htotal] using hm⟩
  let n := Nat.find hex
  have hn : m ≤ rank A ((n:ℤ)-1) := Nat.find_spec hex
  refine ⟨(n:ℤ)-1, le_antisymm ?_ hn⟩
  cases heq : n with
  | zero =>
    unfold rank
    rw [sum_eq_zero (fun S _ => if_neg (by omega : ¬ ((S.sum id : ℕ) : ℤ) ≤ (0:ℕ)-1))]
    omega
  | succ k =>
    have hlt : ¬ m ≤ rank A ((k:ℤ)-1) := Nat.find_min hex (by change k < n; omega)
    have hw := window h ((k:ℤ)-1) 1
    simp only [Nat.cast_one, sub_add_cancel] at hw
    simpa [heq] using (show rank A (k:ℤ) ≤ m by omega)

private def row : ℕ → ℕ
  | 0 => 0x400
  | 1 => 0x200800
  | 2 => 0x40100400c00
  | 3 => 0x8020080200701c0601000
  | 4 => 0x10040100401003c0f03c0e0380d02c0b0280801400
  | 5 => 0x2008020080200801f07c1f07c1e0781e0741d0701a0681a06419060160581504c100400f0340a01800
  | 6 => 0x401004010040100400fc3f0fc3f0fc3e0f83e0f83d0f43d0f03c0ec390e4390e4380e0380dc370d8340d0340cc330c8300c02f0b42a0a82a0a4290a0260982508c200801f0741a05816054130400c01c00
  | 7 => 0x802008020080200802007f1fc7f1fc7f1fc7e1f87e1f87e1f47d1f47d1f07c1f07b1ec7a1e0781e0781e0771dc771dc761d8761d4751d0721c8721c8711c4711c0701bc6d1b46d1b06c1ac691a4681986318c6318c6218862184611805e1785e1745d1705a1685915c541505414c53148501404f1344a1284911c44100401003f0fc3e0f03c0ec390d8360d4330c02c0b02b0a4260881d0741c0681704c0e02000
  | 8 => 0x100401004010040100401003fcff3fcff3fcff3fcfe3f8fe3f8fe3f8fd3f4fd3f4fd3f0fc3f0fc3ecfb3ecfa3e8f93dcf73dcf73dcf73d8f63d8f63d8f53d4f53d4f43d0f43ccf33c8f03c0f03c0f03bcef3bcef3b8ee3b8ed3b4ec3a8ea3a8ea3a4e93a4e83a0e7394e5394e4390e3384e1380de36cdb36cdb36cda368da368d9364d9360d835cd5354d5354d4350d434cd3348d0340d033ccf338cc330cb324c6318c6318c5314c5310c430cc1304c1300c02fcbd2f4bc2e8b72dcb72d8b62d4b32ccb22c0ad2b4ac2a8a728ca328ca3288a2288a1284a02789e2789d2749c2689a26497250942509324c922409023c8d2288a2248721080200801fc7f1f87c1f07b1e4761d8751cc701b06c1ac69198621745d1745c1705b164591605614c53148501344912448118430fc3a0e8390dc340c02b094250902207c1b0581002400
  | _ => 0

private def expand (n m : ℕ) := ((row n) >>> (10*m)) % 1024

private def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

private theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : p n = true ∧ every p n = true := by simpa only [every, Bool.and_eq_true] using h
    by_cases he : i=n
    · simpa [he] using hh.1
    · exact ih hh.2 (by omega)

private def rowCheck (n : ℕ) : Bool :=
  every (fun i => every (fun j => decide
    (expand (n+1) (i+j) ≤ expand n i + max i (expand n j))) (i+1)) (2^n+1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rowsChecked : every rowCheck 8 = true := by decide +kernel

private theorem step_table (n : Fin 8) (i j : Fin (2^n.val+1)) (h : j ≤ i) :
    expand (n.val+1) (i.val+j.val) ≤ expand n.val i.val + max i.val (expand n.val j.val) := by
  have hx := every_spec rowsChecked n.isLt
  exact of_decide_eq_true (every_spec (every_spec (p := fun i => _) (show
    every _ (2^n.val+1) = true from hx) i.isLt) (Nat.lt_succ_of_le h))

private theorem growth (A : Finset ℕ) (w : ℕ) (hw : ∀ x ∈ A, x ≤ w)
    (h8 : A.card ≤ 8) (t : ℤ) : expand A.card (rank A t) ≤ rank A (t+w) := by
  induction A using Finset.induction_on generalizing t with
  | empty =>
    simp only [rank, powerset_empty, sum_singleton, sum_empty, Nat.cast_zero, card_empty]
    split_ifs <;> first | decide | omega
  | @insert a A ha ih =>
    have hb : ∀ x ∈ A, x ≤ w := fun x hx => hw _ (mem_insert_of_mem hx)
    have haw := hw _ (mem_insert_self a A)
    rw [card_insert_of_notMem ha] at h8 ⊢
    rw [rank_insert ha, rank_insert ha]
    let i := rank A t
    let j := rank A (t-a)
    have ji : j ≤ i := rank_mono A (by omega)
    have hi := rank_le A t
    have hj := rank_le A (t-a)
    have hh := step_table ⟨A.card,by omega⟩ ⟨i, Nat.lt_succ_of_le hi⟩
      ⟨j,Nat.lt_succ_of_le hj⟩ ji
    have hb0 := ih hb (by omega) t
    have hb1 := ih hb (by omega) (t-a)
    have hs := rank_mono A (show t ≤ t + w - a by omega)
    have he : t - a + w = t + w - a := by ring
    rw [he] at hb1
    exact hh.trans (Nat.add_le_add hb0 (max_le hs hb1))

private theorem top_cut {A : Finset ℕ} {N a w : ℕ} (h : Distinct A N)
    (hc : A.card = 9) (ha : a ∈ A) (hsmall : ∀ x ∈ A.erase a, x ≤ w) (hw : w ≤ N)
    (m : ℕ) (hm : m ≤ 512) :
    ∃ i j : Fin 257, j ≤ i ∧ i.val+j.val = m ∧
      expand 8 i.val + max i.val (expand 8 j.val) ≤ m+N ∧
      expand 8 i.val + expand 8 j.val ≤ m+w := by
  have hpow : m ≤ 2 ^ A.card := by rwa [hc]
  obtain ⟨t, ht⟩ := exists_rank h hpow
  let B := A.erase a
  have hab : a ∉ B := notMem_erase _ _
  have he : insert a B = A := insert_erase ha
  have hcB : B.card = 8 := by simp [B,card_erase_of_mem ha,hc]
  let i := rank B t
  let j := rank B (t-a)
  have hi := rank_le B t
  have hj := rank_le B (t-a)
  rw [hcB] at hi hj
  have hsplit (s : ℤ) : rank A s = rank B s + rank B (s-a) := by rw [← he, rank_insert hab]
  have him : i+j=m := (hsplit t).symm.trans ht
  refine ⟨⟨i, by omega⟩, ⟨j,by omega⟩, rank_mono B (by omega), him, ?_, ?_⟩
  · have h0 := growth B N (fun x hx => (hsmall x hx).trans hw) (by omega) t
    have h1 := growth B N (fun x hx => (hsmall x hx).trans hw) (by omega) (t-a)
    rw [hcB] at h0 h1
    have heq : t - a + N = t + N - a := by ring
    rw [heq] at h1
    have han := (mem_Icc.mp (h.1 ha)).2
    have hg := rank_mono B (show t ≤ t+N-a by omega)
    exact (Nat.add_le_add h0 (max_le hg h1)).trans (by rw [← hsplit,← ht]; exact window h t N)
  · have h0 := growth B w hsmall (by omega) t
    have h1 := growth B w hsmall (by omega) (t-a)
    rw [hcB] at h0 h1
    have heq : t - a + w = t+w-a := by ring
    rw [heq] at h1
    exact (Nat.add_le_add h0 h1).trans (by rw [← hsplit,← ht]; exact window h t w)

set_option maxRecDepth 10000 in
private theorem table148 : ∀ j : Fin 80,
    158+148 ≤ expand 8 (158-j.val) + max (158-j.val) (expand 8 j.val) := by decide +kernel

set_option maxRecDepth 10000 in
private theorem table143 : ∀ j : Fin 90,
    expand 8 (178-j.val) + max (178-j.val) (expand 8 j.val) ≤ 178+160 →
    178+143 ≤ expand 8 (178-j.val) + expand 8 j.val := by decide +kernel

private theorem top_bounds {A : Finset ℕ} {N : ℕ} (h : Distinct A N)
    (hc : A.card = 9) (hN : N ≤ 160) (a w : ℕ) (ha : a ∈ A)
    (hw : w ≤ N) (hb : ∀ x ∈ A.erase a, x ≤ w) : 148 ≤ N ∧ 143 ≤ w := by
  obtain ⟨i,j,hji,hij,hbig,_⟩ := top_cut h hc ha hb hw 158 (by decide)
  have hji' : j.val ≤ i.val := hji
  have hh := table148 ⟨j.val,by omega⟩
  have hi : 158-j.val=i.val := by omega
  change 158+148 ≤ expand 8 (158-j.val) + max (158-j.val) (expand 8 j.val) at hh
  rw [hi] at hh
  refine ⟨by omega, ?_⟩
  obtain ⟨i,j,hji,hij,hbig,hsm⟩ := top_cut h hc ha hb hw 178 (by decide)
  have hji' : j.val ≤ i.val := hji
  have hi : 178-j.val=i.val := by omega
  have hbig' : expand 8 (178-j.val) + max (178-j.val) (expand 8 j.val) ≤ 178+160 := by
    rw [hi]
    omega
  have hh := table143 ⟨j.val,by omega⟩ hbig'
  change 178+143 ≤ expand 8 (178-j.val) + expand 8 j.val at hh
  rw [hi] at hh
  omega

theorem maximum_ge_148 {A : Finset ℕ} {N : ℕ} (h : Distinct A N)
    (hc : A.card = 9) : 148 ≤ N := by
  by_contra! hN
  have hn : A.Nonempty := card_pos.mp (by omega)
  have ha := max'_mem A hn
  have hb := top_bounds h hc (by omega) (A.max' hn) N ha le_rfl
    (fun _ hx => (mem_Icc.mp (h.1 (mem_of_mem_erase hx))).2)
  omega

end Erd1Replay
#print axioms Erd1Replay.maximum_ge_148
