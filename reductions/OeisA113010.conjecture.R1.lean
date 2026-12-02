import FormalConjectures.OEIS.«113010»

/-!
# Arithmetic reduction for OEIS A113010

For a digit count `d ≥ 10`, at most one power of `d` has exactly `d` digits.
Its only possible exponent is `s = Nat.log d (10 ^ d - 1)`. The residue
`d ^ s ≡ s (mod 9)` gives a preliminary filter. A kernel computation excludes
every count up to 2500, and decimal zero stripping excludes all powers of ten.

H1 asks for a count passing the remaining integer quotient-sum test.
H2 is the general decimal quotient-sum identity, proved in `decimal_quotients`.
The converse `necessary` shows that H1 retains every additional fixed point.
-/

namespace OMA.R_OeisA113010_conjecture_R1

open Finset

lemma forced_exponent {d s : ℕ} (hd : 10 ≤ d)
    (hlo : 10 ^ (d - 1) ≤ d ^ s) (hhi : d ^ s < 10 ^ d) :
    Nat.log d (10 ^ d - 1) = s := by
  have hb : 1 < d := by omega
  have hp : 1 < (10 : ℕ) ^ d := one_lt_pow₀ (by decide) (by omega)
  have hn : 10 ^ d - 1 ≠ 0 := by omega
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.log_lt_iff_lt_pow hb hn).2
    have hm := Nat.mul_le_mul hlo hd
    rw [← Nat.pow_succ, show (d - 1).succ = d by omega, ← Nat.pow_succ] at hm
    omega
  · exact (Nat.le_log_iff_pow_le hb hn).2 (by omega)

lemma small_counts {d s : ℕ} (hd : d < 10) (hhi : d ^ s < 10 ^ d)
    (hlen : (Nat.digits 10 (d ^ s)).length = d)
    (hsum : (Nat.digits 10 (d ^ s)).sum = s) :
    d ^ s = 1 ∨ d ^ s = 32 := by
  rcases d with _ | _ | d
  · cases s <;> simp_all
  · simp
  have hcap : s < 30 := by
    by_contra! h
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have h₂ := Nat.pow_le_pow_left (by omega : 2 ≤ d + 2) s
    have h₃ := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : d + 2 ≤ 9)
    change (d + 2) ^ s < 10 ^ (d + 2) at hhi
    exact (not_lt_of_ge (h₃.trans (le_trans (by decide : 10 ^ 9 ≤ 2 ^ 30) (h₁.trans h₂)))) hhi
  have check : ∀ D : Fin 10, ∀ S : Fin 30,
      (Nat.digits 10 (D.val ^ S.val)).length = D.val →
      (Nat.digits 10 (D.val ^ S.val)).sum = S.val →
      D.val ^ S.val = 1 ∨ D.val ^ S.val = 32 := by decide +kernel
  exact check ⟨_, hd⟩ ⟨_, hcap⟩ hlen hsum

-- At most one power per count needs testing in this range.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma checked_counts (d : ℕ) (hd : 10 ≤ d) (hmax : d < 2501) :
    let s := Nat.log d (10 ^ d - 1)
    let n := d ^ s
    10 ^ (d - 1) ≤ n → n % 9 = s % 9 → (Nat.digits 10 n).sum ≠ s := by
  have check : ∀ D : Fin 2501, 10 ≤ D.val →
      let s := Nat.log D.val (10 ^ D.val - 1)
      let n := D.val ^ s
      10 ^ (D.val - 1) ≤ n → n % 9 = s % 9 → (Nat.digits 10 n).sum ≠ s := by decide +kernel
  exact check ⟨d, hmax⟩ hd

lemma strip_trailing_zeros (k m s : ℕ) (hm : 0 < m) :
    (Nat.digits 10 ((10 ^ k * m) ^ s)).sum = (Nat.digits 10 (m ^ s)).sum := by
  rw [mul_pow, ← pow_mul, Nat.digits_base_pow_mul (by decide) (Nat.pow_pos hm)]
  simp

lemma not_power_of_ten {d s : ℕ} (hd : 10 ≤ d)
    (hlen : (Nat.digits 10 (d ^ s)).length = d)
    (hsum : (Nat.digits 10 (d ^ s)).sum = s) : ∀ k : ℕ, d ≠ 10 ^ k := by
  rintro k rfl
  have hstrip := strip_trailing_zeros k 1 s (by decide)
  simp at hstrip
  have hs : s = 1 := by omega
  subst s
  simp only [pow_one] at hlen
  rw [Nat.length_digits 10 _ (by decide) (by positivity), Nat.log_pow (by decide)] at hlen
  have hk : k ≠ 0 := by rintro rfl; omega
  have h₁ : k < 2 ^ k := Nat.lt_pow_self (by decide)
  have h₂ : (2 : ℕ) ^ k < 10 ^ k := Nat.pow_lt_pow_left (by decide) hk
  omega

-- Search for a power in the permitted size window using only integer arithmetic.
def H1 : Prop :=
  ∃ d : ℕ, 2501 ≤ d ∧ (∀ k : ℕ, d ≠ 10 ^ k) ∧
    let s := Nat.log d (10 ^ d - 1)
    let n := d ^ s
    10 ^ (d - 1) ≤ n ∧ n % 9 = s % 9 ∧ s + 9 * ∑ i ∈ range d, n / 10 ^ (i + 1) = n

-- General decimal quotient-sum identity, independent of the powers being tested.
def H2 : Prop :=
  ∀ n : ℕ, n ≠ 0 → let d := (Nat.digits 10 n).length
    (Nat.digits 10 n).sum + 9 * ∑ i ∈ range d, n / 10 ^ (i + 1) = n

lemma decimal_quotients : H2 := by
  intro n hn
  dsimp
  have h := Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits (p := 10) n
  have hle := Nat.sum_le_ofDigits (Nat.digits 10 n) (by decide : 1 ≤ 10)
  rw [Nat.ofDigits_digits] at hle
  rw [Nat.length_digits 10 n (by decide) hn]
  change (Nat.digits 10 n).sum + 9 * ∑ i ∈ range (Nat.log 10 n).succ, n / 10 ^ i.succ = n
  omega

-- Every further fixed point produces an arithmetic witness. Thus the finite cutoff,
-- modular filter and excluded family lose no possible solution.
lemma necessary {n : ℕ} (hf : OeisA113010.a n = n) (h₁ : n ≠ 1) (h₃₂ : n ≠ 32) : H1 := by
  let d := (Nat.digits 10 n).length
  let s := (Nat.digits 10 n).sum
  change d ^ s = n at hf
  have hhi := Nat.lt_base_pow_length_digits (m := n) (by decide : 1 < 10)
  change n < 10 ^ d at hhi
  have hlen : (Nat.digits 10 (d ^ s)).length = d := by rw [hf]
  have hsum : (Nat.digits 10 (d ^ s)).sum = s := by rw [hf]
  have hd : 10 ≤ d := by
    by_contra! h
    have hsmall := small_counts h (hf ▸ hhi) hlen hsum
    rw [hf] at hsmall
    tauto
  have hlo : 10 ^ (d - 1) ≤ n :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) n).1 (show d - 1 < d by omega)
  have he := forced_exponent (s := s) hd (by simpa only [hf] using hlo) (by simpa only [hf] using hhi)
  have hmod : n % 9 = s % 9 := Nat.modEq_digits_sum 9 10 (by decide) n
  have hbig : 2501 ≤ d := by
    by_contra! h
    have hc := checked_counts d hd h
    dsimp only at hc
    rw [he, hf] at hc
    exact hc hlo hmod rfl
  refine ⟨d, hbig, not_power_of_ten hd hlen hsum, ?_⟩
  dsimp only
  rw [he, hf]
  have hn : n ≠ 0 := by rw [← hf]; exact pow_ne_zero _ (by omega)
  exact ⟨hlo, hmod, decimal_quotients n hn⟩

theorem main : H1 → H2 → type_of% @OeisA113010.conjecture := by
  rintro ⟨d, hd, _, hlo, _, hq⟩ h₂
  let s := Nat.log d (10 ^ d - 1)
  let n := d ^ s
  change 10 ^ (d - 1) ≤ n at hlo
  change s + 9 * ∑ i ∈ range d, n / 10 ^ (i + 1) = n at hq
  have hn : 0 < n := Nat.pow_pos (by omega) (n := s)
  have hp : 1 < 10 ^ d := one_lt_pow₀ (by decide) (by omega)
  have hh : n < 10 ^ d := by
    have := Nat.pow_le_of_le_log (b := d) (by omega : 10 ^ d - 1 ≠ 0) (le_refl s)
    omega
  have hlen : (Nat.digits 10 n).length = d := by
    have := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 hlo
    have := (Nat.digits_length_le_iff (by decide : 1 < 10) n).2 hh
    omega
  have hsum := h₂ n (by omega)
  dsimp at hsum
  rw [hlen] at hsum
  have hs : (Nat.digits 10 n).sum = s := by omega
  have hl : 100 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 10)
    (by omega : 2 ≤ d - 1)).trans hlo
  refine ⟨n, ?_, by omega, by omega⟩
  simp [OeisA113010.a, hlen, hs, n]

end OMA.R_OeisA113010_conjecture_R1
