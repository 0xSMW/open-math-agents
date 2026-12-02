import Std

namespace Ramsey38Reflection

variable {V : Type} [DecidableEq V]

/-- A branch picks a previously unchosen independent seven-set, one of whose vertices
must occur in any putative transversal. Incompatible choices close immediately. -/
def check (adj : V → V → Bool) (family : List (List V)) : Nat → List V → Bool
  | 0, _ => false
  | fuel + 1, chosen =>
    match family.find? (fun s => s.all (fun x => !chosen.contains x)) with
    | none => false
    | some s => s.all (fun x => chosen.any (adj x) || check adj family fuel (x :: chosen))

theorem sound (adj : V → V → Bool) (family : List (List V)) (p : V → Prop)
    (indep : ∀ x y, adj x y = true → p x → p y → False)
    {fuel : Nat} {chosen : List V} (hp : ∀ x ∈ chosen, p x)
    (hc : check adj family fuel chosen = true) :
    ∃ s ∈ family, ∀ x ∈ s, ¬p x := by
  induction fuel generalizing chosen with
  | zero => simp [check] at hc
  | succ fuel ih =>
    simp only [check] at hc
    split at hc
    · contradiction
    · rename_i s hfind
      by_cases h : ∃ x ∈ s, p x
      · obtain ⟨x, hx, px⟩ := h
        have hxok := List.all_eq_true.mp hc x hx
        rcases Bool.or_eq_true_iff.mp hxok with bad | rest
        · obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp bad
          exact False.elim (indep x y hxy px (hp y hy))
        · apply ih _ rest
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact px
          · exact hp y hy
      · exact ⟨s, List.mem_of_find?_eq_some hfind, fun x hx px => h ⟨x,hx,px⟩⟩

#print axioms sound
end Ramsey38Reflection
namespace Ramsey38Witness
abbrev V := Fin 27
def edges : List (V × V) := [(1, 2), (0, 4), (1, 4), (3, 5), (4, 5), (2, 6), (5, 6), (1, 7), (3, 7), (4, 8), (6, 8), (7, 8), (0, 10), (1, 10), (3, 10), (6, 10), (4, 11), (7, 11), (9, 11), (10, 11), (1, 12), (3, 12), (6, 12), (9, 12), (0, 13), (2, 13), (11, 13), (12, 13), (0, 14), (2, 14), (5, 14), (9, 14), (2, 15), (3, 15), (4, 15), (9, 15), (1, 16), (8, 16), (13, 16), (14, 16), (15, 16), (1, 17), (5, 17), (9, 17), (13, 17), (5, 18), (7, 18), (10, 18), (15, 18), (0, 19), (2, 19), (11, 19), (12, 19), (18, 19), (3, 20), (6, 20), (16, 20), (17, 20), (19, 20), (4, 21), (13, 21), (14, 21), (18, 21), (20, 21), (0, 22), (2, 22), (5, 22), (8, 22), (9, 22), (20, 22), (3, 23), (8, 23), (17, 23), (19, 23), (21, 23), (11, 24), (16, 24), (18, 24), (22, 24), (23, 24), (7, 25), (10, 25), (12, 25), (14, 25), (15, 25), (17, 25), (24, 25), (0, 26), (6, 26), (7, 26), (9, 26), (21, 26), (24, 26)]
def s0 : List V := [2, 4, 7, 10, 12, 16, 17]
def s1 : List V := [0, 2, 3, 8, 11, 17, 18]
def s2 : List V := [0, 2, 3, 11, 16, 17, 18]
def s3 : List V := [0, 3, 6, 11, 16, 17, 18]
def s4 : List V := [0, 1, 5, 8, 11, 15, 20]
def s5 : List V := [0, 1, 5, 8, 11, 15, 21]
def s6 : List V := [0, 2, 5, 7, 9, 16, 21]
def s7 : List V := [0, 2, 5, 7, 12, 16, 21]
def s8 : List V := [0, 2, 3, 8, 11, 17, 21]
def s9 : List V := [0, 2, 3, 11, 16, 17, 21]
def s10 : List V := [0, 3, 6, 11, 16, 17, 21]
def s11 : List V := [0, 2, 7, 12, 16, 17, 21]
def s12 : List V := [1, 3, 6, 11, 14, 18, 22]
def s13 : List V := [1, 3, 6, 13, 14, 19, 22]
def s14 : List V := [0, 2, 5, 7, 9, 16, 23]
def s15 : List V := [2, 4, 7, 9, 10, 16, 23]
def s16 : List V := [0, 2, 5, 7, 12, 16, 23]
def s17 : List V := [0, 1, 5, 11, 15, 20, 23]
def s18 : List V := [0, 5, 7, 12, 15, 20, 23]
def s19 : List V := [1, 3, 6, 9, 13, 19, 24]
def s20 : List V := [1, 3, 8, 9, 13, 19, 24]
def s21 : List V := [1, 5, 8, 9, 13, 19, 24]
def s22 : List V := [1, 3, 8, 13, 14, 19, 24]
def s23 : List V := [0, 1, 5, 8, 9, 20, 24]
def s24 : List V := [2, 4, 7, 9, 10, 20, 24]
def s25 : List V := [0, 1, 3, 6, 9, 21, 24]
def s26 : List V := [0, 1, 3, 8, 9, 21, 24]
def s27 : List V := [0, 2, 3, 8, 9, 21, 24]
def s28 : List V := [0, 6, 7, 15, 17, 21, 24]
def s29 : List V := [0, 1, 3, 6, 9, 18, 25]
def s30 : List V := [0, 1, 3, 8, 9, 18, 25]
def s31 : List V := [0, 2, 3, 8, 9, 18, 25]
def s32 : List V := [0, 1, 3, 6, 11, 18, 25]
def s33 : List V := [0, 1, 3, 8, 11, 18, 25]
def s34 : List V := [1, 3, 6, 9, 13, 18, 25]
def s35 : List V := [1, 3, 8, 9, 13, 18, 25]
def s36 : List V := [0, 2, 3, 9, 16, 18, 25]
def s37 : List V := [2, 3, 4, 9, 16, 18, 25]
def s38 : List V := [1, 5, 8, 9, 13, 19, 25]
def s39 : List V := [0, 1, 5, 8, 9, 20, 25]
def s40 : List V := [0, 1, 3, 6, 11, 21, 25]
def s41 : List V := [0, 1, 3, 8, 11, 21, 25]
def s42 : List V := [0, 2, 3, 9, 16, 21, 25]
def s43 : List V := [1, 3, 6, 11, 21, 22, 25]
def s44 : List V := [0, 1, 5, 9, 20, 23, 25]
def s45 : List V := [1, 5, 9, 13, 20, 23, 25]
def s46 : List V := [1, 3, 8, 11, 14, 18, 26]
def s47 : List V := [2, 3, 4, 16, 17, 18, 26]
def s48 : List V := [1, 5, 8, 11, 15, 20, 26]
def s49 : List V := [1, 5, 11, 15, 20, 23, 26]
def s50 : List V := [1, 5, 13, 15, 20, 23, 26]
def sevens : List (List V) := [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47, s48, s49, s50]

theorem checkedSevens : ∀ s ∈ sevens, s.length = 7 ∧ s.Nodup ∧
    ∀ e ∈ edges, ¬ (e.1 ∈ s ∧ e.2 ∈ s) := by decide +kernel

def rows : Array Nat := #[0x4486410, 0x31494, 0x48e042, 0x9094a0, 0x208923, 0x464058, 0x4101524, 0x604090a, 0xc100d0, 0x442d800, 0x204084b, 0x1082690, 0x208224a, 0x231805, 0x2210225, 0x205021c, 0x110e102, 0x2902222, 0x12884a0, 0x941805, 0x6b0048, 0x4946010, 0x1100325, 0x12a0108, 0x6c50800, 0x102d480, 0x12002c1]

def adjacent (x y : V) : Bool := rows[x.val]!.testBit y.val

theorem rows_describe_edges : ∀ x y : V, adjacent x y = true ↔
    (x,y) ∈ edges ∨ (y,x) ∈ edges := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem noExtension (p : V → Prop) (hp : ∀ e ∈ edges, ¬ (p e.1 ∧ p e.2)) :
    ∃ s ∈ sevens, ∀ x ∈ s, ¬p x := by
  apply Ramsey38Reflection.sound adjacent sevens p (fuel := 8) (chosen := [])
  · intro x y ha px py
    rcases (rows_describe_edges x y).mp ha with h | h
    · exact hp (x,y) h ⟨px,py⟩
    · exact hp (y,x) h ⟨py,px⟩
  · simp
  · decide +kernel

#print axioms noExtension
#print axioms checkedSevens
end Ramsey38Witness
