import LatinSquareOrderNineFamilies
import LatinSquareOrderNineCompleteness

namespace OrderNinePrefix.Families

inductive Action where
  | incident (dest : Edge)
  | rainbow (dest : Edge) (cols syms : V)

def Action.dest : Action → Edge
  | .incident e => e
  | .rainbow e _ _ => e

def Action.parity : Action → Bool → Bool
  | .incident _ => Bool.not
  | .rainbow _ _ _ => id

def Action.valid (P : Prefix) (e : Edge) : Action → Bool
  | .incident f => OrderNinePrefix.Families.incident P e f
  | .rainbow f cols syms =>
    let s := get cols
    let t := get syms
    decide (Unused P e) && decide (Unused P f) &&
      decide (∀ i j, s i = s j → i = j) && decide (∀ i j, t i = t j → i = j) &&
      decide ((s 7,t 7) = e) && decide ((s 8,t 8) = f) &&
      decide (∀ i, P i (s (row i)) = t (row i))

def run (P : Prefix) (e : Edge) (b : Bool) : List Action → Option (Edge × Bool)
  | [] => some (e,b)
  | a :: rest => if a.valid P e then run P a.dest (a.parity b) rest else none

theorem run_sound {P e start f b p acts} (w : Walk P start b e)
    (hr : run P e b acts = some (f,p)) : Walk P start p f := by
  induction acts generalizing e b with
  | nil =>
    cases hr
    exact w
  | cons a acts ih =>
    simp only [run] at hr
    split at hr
    next hv =>
      apply ih _ hr
      cases a with
      | incident g => exact w.incident (incident_sound hv)
      | rainbow g s t =>
        simp only [Action.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
        obtain ⟨⟨⟨⟨⟨⟨ue,uf⟩,hs⟩,ht⟩,he⟩,hf⟩,matchEq⟩ := hv
        exact w.rainbow ⟨ue,uf,_,_,hs,ht,he,hf,matchEq⟩
    next => contradiction

theorem run_append {P e f b p args} (h : run P e b args = some (f,p))
    (suf : List Action) : run P e b (args ++ suf) = run P f p suf := by
  induction args generalizing e b with
  | nil =>
    cases h
    rfl
  | cons a args ih =>
    simp only [run] at h
    split at h
    next hv => simpa [run,hv] using ih h
    next => contradiction

theorem transcript_of_walk {P start e b} (w : Walk P start b e) :
    ∃ args, run P start false args = some (e,b) := by
  induction w with
  | startAt => exact ⟨[],rfl⟩
  | @incident k e f _ hi ih =>
    obtain ⟨args,h⟩ := ih
    refine ⟨args ++ [.incident f],(run_append h _).trans ?_⟩
    have ok : incident P e f = true := by simpa [incident,Incident,and_assoc] using hi
    simp [run,Action.valid,Action.dest,Action.parity,ok]
  | @rainbow k e f _ hr ih =>
    obtain ⟨args,h⟩ := ih
    obtain ⟨ue,uf,s,t,hs,ht,he,hf,matchEq⟩ := hr
    refine ⟨args ++ [.rainbow f (digits.map s) (digits.map t)],(run_append h _).trans ?_⟩
    have ok : Action.valid P e (.rainbow f (digits.map s) (digits.map t)) = true := by
      simp only [Action.valid,get_digits,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨ue,uf⟩,hs⟩,ht⟩,he⟩,hf⟩,matchEq⟩
    simp [run,Action.dest,Action.parity,ok]

/-- Kernel replay of finite scripts is a sound and complete certificate system for the
two-coloring contradiction, including contradictions that require multiple rainbow steps. -/
theorem script_iff_noColoring (P : Prefix) :
    (∃ e args, run P e false args = some (e,true)) ↔ ¬ ∃ color : Edge → Bool,
      (∀ e f, Incident P e f → color e ≠ color f) ∧
      (∀ e f, Rainbow P e f → color e = color f) := by
  rw [← oddWalk_iff_noColoring]
  exact ⟨fun ⟨_,_,h⟩ => ⟨_,run_sound Walk.startAt h⟩,
    fun ⟨_,h⟩ => ⟨_,transcript_of_walk h⟩⟩

#print axioms script_iff_noColoring
end OrderNinePrefix.Families
