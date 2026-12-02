import Std

/-! Finite first-moment alteration for edge-colouring constructions. Each coordinate is one
potential edge, with `present` and `absent` equally-weighted labels of their respective types.
A pattern specifies some coordinates and leaves the rest free. Costs count occurrences of
patterns, with independent sets assigned a larger penalty than deletable forbidden copies. -/

namespace Erdos813.Alteration

inductive Pattern : Nat → Type where
  | nil : Pattern 0
  | cons {n : Nat} (bit : Option Bool) (rest : Pattern n) : Pattern (n+1)

def Pattern.mass (present absent : Nat) : {n : Nat} → Pattern n → Nat
  | _, .nil => 1
  | _, .cons head tail =>
    (match head with
      | none => present + absent
      | some true => present
      | some false => absent) * tail.mass present absent

def Pattern.matches : {n : Nat} → Pattern n → List Bool → Bool
  | _, .nil, [] => true
  | _, .cons head tail, b :: bs => (head == none || head == some b) && tail.matches bs
  | _, _, _ => false

def total {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => f a + total f as

/-- Sum over edge assignments, counting the labels that realize each assignment. -/
def weighted (present absent : Nat) : (n : Nat) → (List Bool → Nat) → Nat
  | 0, f => f []
  | n+1, f =>
    present * weighted present absent n (fun s => f (true :: s)) +
    absent * weighted present absent n (fun s => f (false :: s))

private theorem weighted_add (p a n : Nat) (f g : List Bool → Nat) :
    weighted p a n (fun s => f s + g s) = weighted p a n f + weighted p a n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [weighted]
    rw [ih (fun s => f (true :: s)) (fun s => g (true :: s)),
        ih (fun s => f (false :: s)) (fun s => g (false :: s))]
    simp only [Nat.mul_add]
    omega

private theorem weighted_mul (p a n c : Nat) (f : List Bool → Nat) :
    weighted p a n (fun s => c * f s) = c * weighted p a n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [weighted]
    rw [ih (fun s => f (true :: s)), ih (fun s => f (false :: s))]
    simp only [Nat.mul_add, Nat.mul_left_comm]

private theorem weighted_zero (p a n : Nat) : weighted p a n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [weighted, ih]

private theorem weighted_matches (p a : Nat) {n : Nat} (t : Pattern n) :
    weighted p a n (fun s => (t.matches s).toNat) = t.mass p a := by
  induction t with
  | nil => rfl
  | cons head tail ih =>
    cases head with
    | none => simp [weighted, Pattern.matches, Pattern.mass, ih, Nat.add_mul]
    | some b => cases b <;> simp [weighted, Pattern.matches, Pattern.mass, weighted_zero, ih]

private theorem weighted_total (p a : Nat) {n : Nat} (ts : List (Nat × Pattern n)) :
    weighted p a n (fun s => total (fun (c, t) => c * (t.matches s).toNat) ts) =
    total (fun (c, t) => c * t.mass p a) ts := by
  induction ts with
  | nil => exact weighted_zero p a n
  | cons head ts ih =>
    rcases head with ⟨c,t⟩
    simp only [total]
    rw [weighted_add, weighted_mul, weighted_matches, ih]

private theorem weighted_ge (p a n k : Nat) (f : List Bool → Nat)
    (h : ∀ s, s.length = n → k ≤ f s) :
    k * (p + a)^n ≤ weighted p a n f := by
  induction n generalizing f with
  | zero => simpa [weighted] using h [] rfl
  | succ n ih =>
    have h₁ := Nat.mul_le_mul_left p (ih (fun s => f (true :: s))
      (fun s hs => h _ (by simp [hs])))
    have h₀ := Nat.mul_le_mul_left a (ih (fun s => f (false :: s))
      (fun s hs => h _ (by simp [hs])))
    have bound := Nat.add_le_add h₁ h₀
    simpa only [weighted, Nat.pow_succ, ← Nat.add_mul, Nat.mul_assoc,
      Nat.mul_comm, Nat.mul_left_comm] using bound

/-- An explicit finite list of weighted edge patterns admits an assignment costing less than
the budget if its total mass is smaller than the budget times the size of the label space. -/
theorem exists_assignment (p a n budget : Nat) (ts : List (Nat × Pattern n))
    (h : total (fun (c,t) => c * t.mass p a) ts < budget * (p+a)^n) :
    ∃ s : List Bool, s.length = n ∧
      total (fun (c,t) => c * (t.matches s).toNat) ts < budget := by
  apply Classical.byContradiction
  intro hn
  have allhigh : ∀ s : List Bool, s.length = n →
      budget ≤ total (fun (c,t) => c * (t.matches s).toNat) ts := by
    intro s hs
    exact Nat.le_of_not_gt (fun hlt => hn ⟨s,hs,hlt⟩)
  have bound := weighted_ge p a n budget _ allhigh
  rw [weighted_total] at bound
  omega

end Erdos813.Alteration
#print axioms Erdos813.Alteration.exists_assignment

namespace Erdos813.Alteration

/-- Remove one designated vertex from each present forbidden copy. -/
private def discard {V : Type} [DecidableEq V] : List V → List V → List V
  | vs, [] => vs
  | vs, u :: us => discard (vs.erase u) us

private theorem discard_spec {V : Type} [DecidableEq V] (vs us : List V) (hd : vs.Nodup) :
    (discard vs us).Nodup ∧ (discard vs us).length + us.length ≥ vs.length ∧
    ∀ v ∈ discard vs us, v ∈ vs ∧ v ∉ us := by
  induction us generalizing vs with
  | nil => simp [discard, hd]
  | cons u us ih =>
    obtain ⟨hnd, hlen, hmem⟩ := ih (vs.erase u) (hd.erase _)
    refine ⟨hnd, ?_, ?_⟩
    · have h := List.length_erase (a := u) (l := vs)
      simp only [discard, List.length_cons]
      split at h <;> omega
    · intro v hv
      obtain ⟨h₁,h₂⟩ := hmem v hv
      obtain ⟨hne,hin⟩ := hd.mem_erase_iff.mp h₁
      exact ⟨hin, by simpa [hne] using h₂⟩

private theorem weighted_occurrences {V : Type} (p a n : Nat) (ts : List V)
    (t : V → Pattern n) :
    weighted p a n (fun s => (ts.filter (fun v => (t v).matches s)).length) =
      total (fun v => (t v).mass p a) ts := by
  induction ts with
  | nil => exact weighted_zero p a n
  | cons v vs ih =>
    have eqfun : (fun s => ((v :: vs).filter (fun v => (t v).matches s)).length) =
        (fun s => ((t v).matches s).toNat + (vs.filter (fun v => (t v).matches s)).length) := by
      funext s
      cases hh : (t v).matches s <;> simp [hh, Nat.add_comm]
    rw [eqfun, weighted_add, weighted_matches, ih]
    rfl

/-- Vertex alteration for a finite edge-pattern model. Give each forbidden K₄ or spindle
copy a pattern and an anchor in that copy. Give each candidate independent set its missing-edge
pattern. This integer mass inequality yields a choice of edges and surviving vertices such
that all independent-set patterns fail and each realized forbidden copy loses its anchor. -/
theorem exists_alteration {V I F : Type} [DecidableEq V] (p a m budget : Nat)
    (vertices : List V) (distinct : vertices.Nodup)
    (independent : List I) (forbidden : List F)
    (ip : I → Pattern m) (fp : F → Pattern m) (anchor : F → V)
    (bound : budget * total (fun i => (ip i).mass p a) independent +
        total (fun f => (fp f).mass p a) forbidden < budget * (p+a)^m) :
    ∃ (s : List Bool) (keep : List V), s.length = m ∧ keep.Nodup ∧
      vertices.length < keep.length + budget ∧
      (∀ v ∈ keep, v ∈ vertices) ∧
      (∀ i ∈ independent, (ip i).matches s = false) ∧
      (∀ f ∈ forbidden, (fp f).matches s = true → anchor f ∉ keep) := by
  let ni := fun s => (independent.filter (fun i => (ip i).matches s)).length
  let bad := fun s => forbidden.filter (fun f => (fp f).matches s)
  have hav : ∃ s : List Bool, s.length = m ∧ budget * ni s + (bad s).length < budget := by
    apply Classical.byContradiction
    intro hn
    have h := weighted_ge p a m budget (fun s => budget * ni s + (bad s).length)
      (fun s hs => Nat.le_of_not_gt (fun hlt => hn ⟨s,hs,hlt⟩))
    simp only [ni, bad, weighted_add, weighted_mul, weighted_occurrences] at h
    omega
  obtain ⟨s, hs, hcost⟩ := hav
  have hni : ni s = 0 := by
    apply Classical.byContradiction
    intro hpos
    have hh := Nat.mul_le_mul_left budget (show 1 ≤ ni s by omega)
    rw [Nat.mul_one] at hh
    omega
  let anchors := (bad s).map anchor
  obtain ⟨hd, hlen, hmem⟩ := discard_spec vertices anchors distinct
  refine ⟨s, discard vertices anchors, hs, hd, ?_, fun v hv => (hmem v hv).1, ?_, ?_⟩
  · simp only [anchors, List.length_map] at hlen ⊢
    omega
  · intro i hi
    have he : independent.filter (fun j => (ip j).matches s) = [] :=
      List.length_eq_zero_iff.mp hni
    cases h : (ip i).matches s with
    | false => rfl
    | true =>
      have hm : i ∈ independent.filter (fun j => (ip j).matches s) :=
        List.mem_filter.mpr ⟨hi,h⟩
      simp [he] at hm
  · intro f hf hp hv
    exact (hmem _ hv).2 (List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨hf,hp⟩,rfl⟩)

end Erdos813.Alteration
#print axioms Erdos813.Alteration.exists_alteration

namespace Erdos813.Alteration

/-- A common bit value on a prescribed set of edges, with all other edges free. -/
def fixed {E : Type} (test : E → Bool) (bit : Bool) : (edges : List E) → Pattern edges.length
  | [] => .nil
  | e :: es => .cons (if test e then some bit else none) (fixed test bit es)

/-- The numerator of the probability of an all-present or all-absent pattern. -/
theorem mass_fixed {E : Type} (p a : Nat) (test : E → Bool) (bit : Bool) (es : List E) :
    (fixed test bit es).mass p a =
      (if bit then p else a)^(es.filter test).length *
        (p+a)^(es.filter (fun e => !(test e))).length := by
  induction es with
  | nil => simp [fixed, Pattern.mass]
  | cons e es ih =>
    cases he : test e <;> cases bit <;>
      simp [fixed, he, Pattern.mass, ih, Nat.pow_succ, Nat.mul_comm,
        Nat.mul_left_comm, Nat.mul_assoc] at *

def edgeValue {E : Type} [DecidableEq E] (e : E) : List E → List Bool → Bool
  | f :: fs, b :: bs => if e = f then b else edgeValue e fs bs
  | _, _ => false

/-- Fixed-edge patterns have their usual graph semantics on a list of distinct edges. -/
theorem matches_fixed {E : Type} [DecidableEq E] (test : E → Bool) (bit : Bool)
    (es : List E) (s : List Bool) (hd : es.Nodup) (hs : s.length = es.length) :
    (fixed test bit es).matches s = true ↔
      ∀ e ∈ es, test e = true → edgeValue e es s = bit := by
  induction es generalizing s with
  | nil =>
    have := List.length_eq_zero_iff.mp hs
    subst s
    simp [fixed, Pattern.matches]
  | cons e es ih =>
    cases s with
    | nil => simp at hs
    | cons b bs =>
      have hlen : bs.length = es.length := by simpa using hs
      have hnd := List.nodup_cons.mp hd
      have htail := ih bs hnd.2 hlen
      constructor
      · intro h f hf ht
        rcases List.mem_cons.mp hf with he | hin
        · subst f
          simpa [fixed, Pattern.matches, ht, edgeValue, eq_comm] using
            (show b = bit from by
              cases bit <;> cases b <;> simp_all [fixed, Pattern.matches])
        · have hne : f ≠ e := fun heq => hnd.1 (heq ▸ hin)
          have rest : (fixed test bit es).matches bs = true := by
            cases he : test e <;> simp_all [fixed, Pattern.matches]
          simpa [edgeValue, hne] using htail.mp rest f hin ht
      · intro h
        have rest := htail.mpr (by
          intro f hf ht
          have hne : f ≠ e := fun heq => hnd.1 (heq ▸ hf)
          simpa [edgeValue, hne] using h f (List.mem_cons_of_mem _ hf) ht)
        cases he : test e with
        | false => simp [fixed, he, Pattern.matches, rest]
        | true =>
          have hb : b = bit := by simpa [edgeValue] using h e (by simp) he
          simp [fixed, he, Pattern.matches, rest, hb]

end Erdos813.Alteration
#print axioms Erdos813.Alteration.mass_fixed
#print axioms Erdos813.Alteration.matches_fixed

namespace Erdos813.Alteration

/-- A finite graph construction criterion. Take `edges` to be the unordered pairs of the
listed vertices, `ie i` to select the edges within a candidate independent set, and `fe f`
to select the edges of a candidate forbidden copy. The resulting colouring supplies at
least one present edge in every candidate independent set. On the surviving vertices every
forbidden copy has a missing edge. -/
theorem exists_edge_coloring {V E I F : Type} [DecidableEq V] [DecidableEq E]
    (p a budget : Nat) (vs : List V) (hv : vs.Nodup) (edges : List E) (he : edges.Nodup)
    (is : List I) (fs : List F) (ie : I → E → Bool) (fe : F → E → Bool) (anchor : F → V)
    (bound :
      budget * total (fun i => a^(edges.filter (ie i)).length *
        (p+a)^(edges.filter (fun e => !(ie i e))).length) is +
      total (fun f => p^(edges.filter (fe f)).length *
        (p+a)^(edges.filter (fun e => !(fe f e))).length) fs <
      budget * (p+a)^edges.length) :
    ∃ (on : E → Bool) (keep : List V), keep.Nodup ∧ vs.length < keep.length + budget ∧
      (∀ v ∈ keep, v ∈ vs) ∧
      (∀ i ∈ is, ∃ e ∈ edges, ie i e = true ∧ on e = true) ∧
      (∀ f ∈ fs, anchor f ∈ keep → ∃ e ∈ edges, fe f e = true ∧ on e = false) := by
  obtain ⟨s,keep,hs,hd,hlen,hkeep,hi,hf⟩ := exists_alteration p a edges.length budget
    vs hv is fs (fun i => fixed (ie i) false edges) (fun f => fixed (fe f) true edges)
    anchor (by simpa only [mass_fixed, Bool.false_eq_true, if_false, if_true] using bound)
  refine ⟨fun e => edgeValue e edges s, keep, hd, hlen, hkeep, ?_, ?_⟩
  · intro i him
    apply Classical.byContradiction
    intro hn
    have hall := (matches_fixed (ie i) false edges s he hs).mpr (by
      intro e he hin
      cases hb : edgeValue e edges s with
      | false => rfl
      | true => exact False.elim (hn ⟨e,he,hin,hb⟩))
    simp_all
  · intro f hfm ha
    apply Classical.byContradiction
    intro hn
    apply hf f hfm _ ha
    apply (matches_fixed (fe f) true edges s he hs).mpr
    intro e he hin
    cases hb : edgeValue e edges s with
    | true => rfl
    | false => exact False.elim (hn ⟨e,he,hin,hb⟩)

end Erdos813.Alteration
#print axioms Erdos813.Alteration.exists_edge_coloring
