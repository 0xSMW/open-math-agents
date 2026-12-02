import LatinSquareOrderNineFamilies
import LatinSquareOrderNineCompleteness
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

namespace OrderNinePrefix.Registered

abbrev R := {i : Fin 9 // i ≠ 7 ∧ i ≠ 8}

def pack (i : Fin 7) : R := ⟨row i, by
  constructor <;> intro he <;> have eqn := congrArg Fin.val he <;>
    change i.val = _ at eqn <;> omega⟩

def unpack (i : R) : Fin 7 := ⟨i.val.val, by
  have h₇ : i.val.val ≠ 7 := fun h => i.property.1 (Fin.ext h)
  have h₈ : i.val.val ≠ 8 := fun h => i.property.2 (Fin.ext h)
  have hi := i.val.isLt
  omega⟩

def full (P : R → Fin 9 → Fin 9) : Prefix := fun i => P (pack i)

def NoColoring (P : R → Fin 9 → Fin 9) : Prop :=
  let unused := fun e : Fin 9 × Fin 9 => ∀ i, P i e.1 ≠ e.2
  ¬ ∃ χ : (Fin 9 × Fin 9) → Bool,
    (∀ e f, unused e → unused f → e≠f → (e.1=f.1 ∨ e.2=f.2) → χ e≠χ f) ∧
    (∀ e f, unused e → unused f →
      (∃ σ τ : Equiv.Perm (Fin 9), σ 7=e.1 ∧ σ 8=f.1 ∧ τ 7=e.2 ∧ τ 8=f.2 ∧
        ∀ i : R, P i (σ i) = τ i) → χ e=χ f)

/-- An odd walk refutes precisely the coloring quantified by the registered order-nine H1 and H2. -/
theorem ofWalk (P : R → Fin 9 → Fin 9) (w : ∃ e, Walk (full P) e true e) : NoColoring P := by
  intro ⟨χ,opp,agr⟩
  obtain ⟨start,walk⟩ := w
  have unused {e} (h : Unused (full P) e) (i : R) : P i e.1 ≠ e.2 := h (unpack i)
  apply noColoringOfWalk walk χ
  · intro e f h
    exact opp e f (unused h.1) (unused h.2.1) h.2.2.1 h.2.2.2
  · intro e f ⟨ue,uf,s,t,hs,ht,se,sf,hm⟩
    apply agr e f (unused ue) (unused uf)
    have s_inj : Function.Injective s := fun _ _ => hs _ _
    have t_inj : Function.Injective t := fun _ _ => ht _ _
    exact ⟨Equiv.ofBijective s ⟨s_inj,Finite.injective_iff_surjective.mp s_inj⟩,
      Equiv.ofBijective t ⟨t_inj,Finite.injective_iff_surjective.mp t_inj⟩,
      congrArg Prod.fst se,congrArg Prod.fst sf,congrArg Prod.snd se,congrArg Prod.snd sf,
      fun i => hm (unpack i)⟩

/-- The walk certificate system is complete for the exact constraint language used
by both registered branches, for every prefix before imposing any normalization. -/
theorem iffOddWalk (P : R → Fin 9 → Fin 9) : NoColoring P ↔ ∃ e, Walk (full P) e true e := by
  refine ⟨?_,ofWalk P⟩
  intro noColor
  apply (oddWalk_iff_noColoring (full P)).mpr
  intro ⟨col,opp,agr⟩
  apply noColor
  refine ⟨col,?_,?_⟩
  · intro e f ue uf ne inc
    exact opp e f ⟨fun i => ue (pack i),fun i => uf (pack i),ne,inc⟩
  · intro e f ue uf ⟨s,t,sa,sb,ta,tb,hm⟩
    exact agr e f ⟨fun i => ue (pack i),fun i => uf (pack i),s,t,
      fun _ _ h => s.injective h,fun _ _ h => t.injective h,Prod.ext sa ta,Prod.ext sb tb,fun i => hm (pack i)⟩

#print axioms ofWalk
#print axioms iffOddWalk
end OrderNinePrefix.Registered
