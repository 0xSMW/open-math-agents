import Ladder149
import Rank149
import Search149

namespace Erd1Engine
theorem maximum_ge_150 {A : Finset ℕ} {N : ℕ} (h : Distinct A N) (hc : A.card = 9) : 150 ≤ N :=
  raise_lower (m := 149) maximum_ge_149
    (fun hA hc ha => Scan149.exclude
      ⟨hA, hc, by decide, fun _ hs hn hu => N149.bounds hA hc hs hn hu⟩ ha) h hc
end Erd1Engine
#print axioms Erd1Engine.maximum_ge_150
