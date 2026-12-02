import Lower148
import Rank148
import Search148

namespace Erd1Engine
open Finset

/-- Excluding the next possible maximum raises a lower bound by one. -/
theorem raise_lower {m : ℕ}
    (prior : ∀ {A : Finset ℕ} {N : ℕ}, Distinct A N → A.card = 9 → m ≤ N)
    (exclude : ∀ {A : Finset ℕ}, Distinct A m → A.card = 9 → m ∈ A → False)
    {A : Finset ℕ} {N : ℕ} (h : Distinct A N) (hc : A.card = 9) : m+1 ≤ N := by
  have hn : A.Nonempty := card_pos.mp (by omega)
  let a := A.max' hn
  have ha : a ∈ A := max'_mem A hn
  have hm : Distinct A a :=
    ⟨fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (h.1 hx)).1, le_max' A x hx⟩, h.2⟩
  have hlow := prior hm hc
  have hhi := (mem_Icc.mp (h.1 ha)).2
  by_contra! ht
  have he : a = m := by omega
  exact exclude (he ▸ hm) hc (he ▸ ha)

theorem maximum_ge_149 {A : Finset ℕ} {N : ℕ} (h : Distinct A N) (hc : A.card = 9) : 149 ≤ N := by
  have compare (r : ℕ) (hl : 1 ≤ r) (hu : r ≤ 8) : Scan148.bd r ≤ bound148 r := by
    interval_cases r <;> decide
  exact raise_lower (m := 148) Erd1Replay.maximum_ge_148
    (fun hA hc ha => Scan148.exclude
      ⟨hA, hc, by decide, fun B hs hn hu => (compare B.card (card_pos.mpr hn) hu).trans (bounds148 hA hc hs hn hu)⟩ ha) h hc
end Erd1Engine
#print axioms Erd1Engine.maximum_ge_149
