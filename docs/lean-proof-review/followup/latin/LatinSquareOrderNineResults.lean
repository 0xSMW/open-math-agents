import LatinSquareOrderNineRegistered
import LatinSquareOrderNineMarked
import LatinShortFiveAll

namespace OrderNinePrefix.Registered
open Families

def markedSix (u : Fin 8) : Six :=
  [Family0.six, Family1.six, Family2.six, Family3.six, Family4.six, Family5.six,
    Family6.six, Family7.six][u.val]?.getD Family0.six

private theorem good (u : Fin 8) : GoodSix (markedSix u) := by
  obtain ⟨i,hi⟩ := u
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> subst i
  · exact Family0.allPrefixes
  · exact Family1.allPrefixes
  · exact Family2.allPrefixes
  · exact Family3.allPrefixes
  · exact Family4.allPrefixes
  · exact Family5.allPrefixes
  · exact Family6.allPrefixes
  · exact Family7.allPrefixes

private theorem rowInj (P : R → Fin 9 → Fin 9) (inj : ∀ i, Function.Injective (P i)) :
    ∀ i, OneToOne (full P i) := fun i _ _ h => inj (pack i) h

private theorem colInj (P : R → Fin 9 → Fin 9) (inj : ∀ j, Function.Injective (fun i => P i j)) :
    ∀ j i k, full P i j = full P k j → i = k := by
  intro j i k eqn
  exact Fin.ext (congrArg (fun z : R => z.val.val) (inj j eqn))

/-- For each of the eight registered second-row representatives, solve the exact
coloring conclusion for all normalized prefixes with rows 2 through 5 fixed as listed. -/
theorem markedSixNoColoring (u : Fin 8) (P : R → Fin 9 → Fin 9)
    (ri : ∀ i, Function.Injective (P i)) (ci : ∀ j, Function.Injective (fun i => P i j))
    (norm : ∀ i, P i 0 = i.val)
    (rows : ∀ i j, P (pack (embed i)) j = markedSix u i j) : NoColoring P :=
  ofWalk P (good u (full P) (rowInj P ri) (colInj P ci) (norm (pack 6)) rows)

/-- For the marked (3,3,3) cycle type, rows 0 through 4 suffice for this family.
Rows 5 and 6 range freely over all normalized Latin continuations. -/
theorem shortFiveNoColoring (P : R → Fin 9 → Fin 9)
    (ri : ∀ i, Function.Injective (P i)) (ci : ∀ j, Function.Injective (fun i => P i j))
    (norm : ∀ i, P i 0 = i.val)
    (rows : ∀ i j, P (pack (embed5 i)) j = ShortFive.five i j) : NoColoring P :=
  ofWalk P (ShortFive.canonicalShortFive (full P) (rowInj P ri) (colInj P ci)
    (norm (pack 5)) (norm (pack 6)) rows)

#print axioms markedSixNoColoring
#print axioms shortFiveNoColoring
end OrderNinePrefix.Registered
