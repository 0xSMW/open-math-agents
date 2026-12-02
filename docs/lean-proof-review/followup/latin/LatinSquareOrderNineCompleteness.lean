import LatinSquareOrderNineCyclicPrefix

namespace OrderNinePrefix

namespace Walk
theorem incident_symm {P e f} (h : Incident P e f) : Incident P f e :=
  ⟨h.2.1,h.1,Ne.symm h.2.2.1,h.2.2.2.elim (fun a => Or.inl a.symm) (fun a => Or.inr a.symm)⟩

theorem rainbow_symm {P e f} (h : Rainbow P e f) : Rainbow P f e := by
  obtain ⟨ue,uf,s,t,hs,ht,he,hf,h⟩ := h
  have inj : OneToOne swapTail := by unfold OneToOne; decide
  have earlier : ∀ i, swapTail (row i) = row i := by decide
  exact ⟨uf,ue,fun i => s (swapTail i),fun i => t (swapTail i),
    fun _ _ eqn => inj _ _ (hs _ _ eqn),fun _ _ eqn => inj _ _ (ht _ _ eqn),
    hf,he,fun i => by simpa only [earlier] using h i⟩

theorem concat {P a b c i j} (u : Walk P a i b) (v : Walk P b j c) : Walk P a (Bool.xor i j) c := by
  induction v with
  | startAt => simpa using u
  | rainbow _ h ih => exact ih.rainbow h
  | @incident k _ _ _ h ih =>
    have e : Bool.xor i (!k) = !(Bool.xor i k) := by cases i <;> cases k <;> rfl
    rw [e]
    exact ih.incident h

theorem reverse {P a b p} (w : Walk P a p b) : Walk P b p a := by
  induction w with
  | startAt => exact Walk.startAt
  | @rainbow k e f _ h ih =>
    have edge : Walk _ f false e := Walk.startAt.rainbow (rainbow_symm h)
    simpa using concat edge ih
  | @incident k e f _ h ih =>
    have edge : Walk _ f true e := Walk.startAt.incident (incident_symm h)
    simpa using concat edge ih
end Walk

def Connected (P : Prefix) (a b : Edge) : Prop := ∃ p, Walk P a p b

theorem connected_trans {P a b c} (u : Connected P a b) (v : Connected P b c) : Connected P a c :=
  let ⟨_,w⟩ := u
  let ⟨_,z⟩ := v
  ⟨_,w.concat z⟩

theorem connected_symm {P a b} (u : Connected P a b) : Connected P b a :=
  let ⟨_,w⟩ := u
  ⟨_,w.reverse⟩

private noncomputable def chooseRoot (pred : Edge → Prop) (h : ∃ e, pred e) := Classical.choose h

private theorem chooseRoot_spec (pred : Edge → Prop) (h : ∃ e, pred e) :
    pred (chooseRoot pred h) := Classical.choose_spec h

private theorem containsStart (P : Prefix) (e : Edge) : ∃ x, Connected P e x :=
  ⟨e,false,Walk.startAt⟩

private noncomputable def root (P : Prefix) (e : Edge) := chooseRoot (Connected P e) (containsStart P e)

private theorem root_connected (P : Prefix) (e : Edge) : Connected P (root P e) e :=
  connected_symm (chooseRoot_spec (Connected P e) (containsStart P e))

private theorem root_same {P a b} (h : Connected P a b) : root P a = root P b := by
  have eqn : Connected P a = Connected P b := by
    funext v
    exact propext ⟨connected_trans (connected_symm h),connected_trans h⟩
  unfold root
  congr 1

/-- Completeness for every seven-row prefix. An unsatisfiable coloring always admits
a finite odd closed walk, also when several distinct rainbow equalities are necessary. -/
theorem oddWalk_iff_noColoring (P : Prefix) :
    (∃ e, Walk P e true e) ↔ ¬ ∃ color : Edge → Bool,
      (∀ e f, Incident P e f → color e ≠ color f) ∧
      (∀ e f, Rainbow P e f → color e = color f) := by
  classical
  constructor
  · intro ⟨e,w⟩ ⟨color,opposite,agree⟩
    exact noColoringOfWalk w color opposite agree
  intro noColor
  apply Classical.byContradiction
  intro noOdd
  let color (e : Edge) := decide (Walk P (root P e) true e)
  have unique {x y p q} (u : Walk P x p y) (v : Walk P x q y) : p = q := by
    have bad := u.concat v.reverse
    cases p <;> cases q
    · rfl
    · exact False.elim (noOdd ⟨x,bad⟩)
    · exact False.elim (noOdd ⟨x,bad⟩)
    · rfl
  have colored {e p} (w : Walk P (root P e) p e) : color e = p := by
    cases p with
    | true => exact decide_eq_true w
    | false =>
      apply decide_eq_false
      intro odd
      exact Bool.noConfusion (unique w odd)
  apply noColor
  refine ⟨color,?_,?_⟩
  · intro e f h
    have eqn := root_same (P := P) (a := e) (b := f) ⟨true,Walk.startAt.incident h⟩
    obtain ⟨p,w⟩ := root_connected P e
    have u := w.incident h
    rw [eqn] at u
    rw [colored w,colored u]
    cases p <;> decide
  · intro e f h
    have eqn := root_same (P := P) (a := e) (b := f) ⟨false,Walk.startAt.rainbow h⟩
    obtain ⟨p,w⟩ := root_connected P e
    have u := w.rainbow h
    rw [eqn] at u
    exact (colored w).trans (colored u).symm

#print axioms oddWalk_iff_noColoring
end OrderNinePrefix
