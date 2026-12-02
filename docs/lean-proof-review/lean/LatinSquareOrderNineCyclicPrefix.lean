import Std

/-! Supporting results for the finite seven-row coloring reduction at order nine.
An alternating path of constraints can certify that no coloring exists. The
partial transversal may change at each equality step. The final theorem tests
one explicit prefix using the diagonal partial transversal and three incidence
steps. The exhaustions over all normalized prefixes are still needed. -/

namespace OrderNinePrefix

abbrev Edge := Fin 9 × Fin 9
abbrev Prefix := Fin 7 → Fin 9 → Fin 9

def row (i : Fin 7) : Fin 9 := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

def Unused (P : Prefix) (e : Edge) : Prop := ∀ i, P i e.1 ≠ e.2

instance (P : Prefix) (e : Edge) : Decidable (Unused P e) :=
  inferInstanceAs (Decidable (∀ i, P i e.1 ≠ e.2))

def Incident (P : Prefix) (e f : Edge) : Prop :=
  Unused P e ∧ Unused P f ∧ e ≠ f ∧ (e.1 = f.1 ∨ e.2 = f.2)

def OneToOne (s : Fin 9 → Fin 9) : Prop := ∀ i j, s i = s j → i = j

def Rainbow (P : Prefix) (e f : Edge) : Prop :=
  Unused P e ∧ Unused P f ∧ ∃ s t : Fin 9 → Fin 9,
    OneToOne s ∧ OneToOne t ∧
    (s 7, t 7) = e ∧ (s 8, t 8) = f ∧ ∀ i, P i (s (row i)) = t (row i)

/-- The bit records the parity of incidence steps taken from the first edge.
Rainbow steps preserve the color and incidence steps reverse it. -/
inductive Walk (P : Prefix) (start : Edge) : Bool → Edge → Prop where
  | startAt : Walk P start false start
  | rainbow {b e f} : Walk P start b e → Rainbow P e f → Walk P start b f
  | incident {b e f} : Walk P start b e → Incident P e f → Walk P start (!b) f

private theorem complement {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem Walk.sound {P start parity finish} (walk : Walk P start parity finish)
    (color : Edge → Bool)
    (opposite : ∀ e f, Incident P e f → color e ≠ color f)
    (agree : ∀ e f, Rainbow P e f → color e = color f) :
    color finish = (if parity then !(color start) else color start) := by
  induction walk with
  | startAt => rfl
  | rainbow _ h ih => exact (agree _ _ h).symm.trans ih
  | @incident b e f _ h ih =>
    rw [complement (opposite _ _ h), ih]
    cases b <;> simp

/-- A listed odd closed walk is a replayable refutation for the prefix. -/
theorem noColoringOfWalk {P start} (walk : Walk P start true start)
    (color : Edge → Bool)
    (opposite : ∀ e f, Incident P e f → color e ≠ color f)
    (agree : ∀ e f, Rainbow P e f → color e = color f) : False := by
  have h := walk.sound color opposite agree
  cases hc : color start <;> simp [hc] at h

def double (i : Fin 9) : Fin 9 := i + i

private theorem diagonalInj : OneToOne double := by
  unfold OneToOne
  decide

/-- The certificate works for every prefix meeting these local conditions. -/
theorem diagonalWalk (P : Prefix)
    (diag : ∀ i, P i (row i) = double (row i))
    (a : Unused P (7,5)) (b : Unused P (7,6))
    (c : Unused P (8,6)) (d : Unused P (8,7)) :
    Walk P (7,5) true (7,5) := by
  have matched : Rainbow P (7,5) (8,7) :=
    ⟨a, d, id, double, (fun _ _ h => h), diagonalInj, rfl, rfl, diag⟩
  have i₁ : Incident P (8,7) (8,6) := ⟨d,c,by decide,Or.inl rfl⟩
  have i₂ : Incident P (8,6) (7,6) := ⟨c,b,by decide,Or.inr rfl⟩
  have i₃ : Incident P (7,6) (7,5) := ⟨b,a,by decide,Or.inl rfl⟩
  exact ((((Walk.startAt.rainbow matched).incident i₁).incident i₂).incident i₃)

def cyclic (i : Fin 7) (j : Fin 9) : Fin 9 := row i + j

theorem noCyclicColoring (color : Edge → Bool)
    (opposite : ∀ e f, Incident cyclic e f → color e ≠ color f)
    (agree : ∀ e f, Rainbow cyclic e f → color e = color f) : False :=
  noColoringOfWalk (diagonalWalk cyclic (fun _ => rfl)
    (by decide) (by decide) (by decide) (by decide)) color opposite agree

def swapTail (i : Fin 9) : Fin 9 := if i = 7 then 8 else if i = 8 then 7 else i

private theorem swapInj : OneToOne swapTail := by unfold OneToOne; decide

private theorem earlier (i : Fin 9) (h₇ : i ≠ 7) (h₈ : i ≠ 8) :
    ∃ k, row k = i := by
  refine ⟨⟨i.val, ?_⟩, rfl⟩
  have h : i.val < 9 := i.isLt
  have h' : i.val ≠ 7 := fun he => h₇ (Fin.ext he)
  have h'' : i.val ≠ 8 := fun he => h₈ (Fin.ext he)
  omega

def HasTransversal (mat : Fin 9 → Fin 9 → Fin 9) : Prop :=
  ∃ s, OneToOne s ∧ OneToOne (fun i => mat i (s i))

/-- A certificate for a seven-row prefix gives a transversal in each Latin
completion. The Latin assumptions are expressed in terms of the entries, so
the proof runs against Lean's standard library alone. -/
theorem transversalOfWalk (mat : Fin 9 → Fin 9 → Fin 9) {start : Edge}
    (walk : Walk (fun i => mat (row i)) start true start)
    (inj : ∀ r, OneToOne (mat r))
    (covers : ∀ j k, ∃ i, mat i j = k) : HasTransversal mat := by
  classical
  apply Classical.byContradiction
  intro no
  let P : Prefix := fun i => mat (row i)
  let color (e : Edge) := decide (mat 7 e.1 = e.2)
  have first {e : Edge} (h : color e = true) : mat 7 e.1 = e.2 := of_decide_eq_true h
  have last {e : Edge} (unused : Unused P e) (h : color e = false) :
      mat 8 e.1 = e.2 := by
    obtain ⟨i,hi⟩ := covers e.1 e.2
    by_cases h₇ : i = 7
    · subst i
      simp [color,hi] at h
    by_cases h₈ : i = 8
    · simpa [h₈] using hi
    · obtain ⟨k,rfl⟩ := earlier i h₇ h₈
      exact False.elim (unused k hi)
  have distinct {e f : Edge} (edge : Incident P e f) (r : Fin 9)
      (he : mat r e.1 = e.2) (hf : mat r f.1 = f.2) : False := by
    apply edge.2.2.1
    rcases edge.2.2.2 with col | sym
    · exact Prod.ext col (he.symm.trans ((congrArg (mat r) col).trans hf))
    · exact Prod.ext (inj r _ _ (he.trans (sym.trans hf.symm))) sym
  apply noColoringOfWalk walk color
  · intro e f inc same
    cases ce : color e with
    | false => exact distinct inc 8 (last inc.1 ce) (last inc.2.1 (same ▸ ce))
    | true => exact distinct inc 7 (first ce) (first (same ▸ ce))
  · intro e f matchEdge
    obtain ⟨ue,uf,s,t,hs,ht,rfl,rfl,h⟩ := matchEdge
    have fill (p : Fin 9 → Fin 9) (hp : OneToOne p)
        (entries : ∀ i, mat i (s (p i)) = t (p i)) : False := by
      apply no
      exact ⟨fun i => s (p i), fun _ _ eqn => hp _ _ (hs _ _ eqn),
        fun i j eqn => hp _ _ (ht _ _ ((entries i).symm.trans (eqn.trans (entries j))))⟩
    cases ce : color (s 7,t 7) <;> cases cf : color (s 8,t 8)
    · rfl
    · exfalso
      apply fill swapTail swapInj
      intro i
      by_cases h₇ : i = 7
      · subst i
        exact first cf
      by_cases h₈ : i = 8
      · subst i
        exact last ue ce
      · obtain ⟨k,hk⟩ := earlier i h₇ h₈
        simpa [swapTail,h₇,h₈,hk,P] using h k
    · exfalso
      apply fill id (fun _ _ eqn => eqn)
      intro i
      by_cases h₇ : i = 7
      · subst i
        exact first ce
      by_cases h₈ : i = 8
      · subst i
        exact last uf cf
      · obtain ⟨k,rfl⟩ := earlier i h₇ h₈
        exact h k
    · rfl

#print axioms transversalOfWalk
#print axioms noCyclicColoring

end OrderNinePrefix
