import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
namespace Erdos1
abbrev IsSumDistinctSet (A : Finset ℕ) (N : ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective
end Erdos1

theorem attainable : ∃ A : Finset ℕ, Erdos1.IsSumDistinctSet A 161 ∧ A.card = 9 := by
    have hinj : Set.InjOn (fun S : Finset ℕ => S.sum id)
        (↑(({77, 117, 137, 148, 154, 157, 159, 160, 161} : Finset ℕ).powerset) :
          Set (Finset ℕ)) :=
      Finset.card_image_iff.mp (by decide +kernel)
    refine ⟨{77, 117, 137, 148, 154, 157, 159, 160, 161}, ⟨by decide, ?_⟩, by decide⟩
    intro S T h
    obtain ⟨S, hS⟩ := S
    obtain ⟨T, hT⟩ := T
    exact Subtype.ext (hinj hS hT h)

#print axioms attainable
