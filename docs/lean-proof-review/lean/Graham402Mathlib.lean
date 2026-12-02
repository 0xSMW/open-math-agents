import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Graham402Core

namespace Graham402Certificates

/-- This is the full proposition of Erdos402.erdos_402.R2.H2.R1.H1.R1.H1.
The certificate also covers prime cardinalities. -/
theorem finitePrimePairCoverage :
    ∀ n : ℕ, 7001 ≤ n → n ≤ 1000000 → ¬n.Prime →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < p ∧ p < 2 * n ∧
        3 * n ≤ 2 * p ∧ 3 < p - n ∧ q ∈ Finset.Icc (p - n) n ∧
        (2 * n - p)^2 < p - n := by
  intro n hlo hhi _
  obtain ⟨p,q,hp,hq,hn,h2,h3,hgap,hqlo,hqhi,hsquare⟩ := mediumPrimePairs n hlo hhi
  exact ⟨p,q,Nat.prime_def_lt.mpr hp,Nat.prime_def_lt.mpr hq,hn,h2,h3,hgap,
    Finset.mem_Icc.mpr ⟨hqlo,hqhi⟩,hsquare⟩

end Graham402Certificates
#print axioms Graham402Certificates.finitePrimePairCoverage
