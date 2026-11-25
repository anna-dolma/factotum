import Factotum.TotalDFA.Elab
import Factotum.DFA.Elab
import Factotum.Basic
import Factotum.TotalDFA.Lemmas
import Factotum.DFA.Lemmas
import Factotum.FAToString

/- L₁ = {a^2n * ab * c^2(m+1) | n>0, m ∈ ℕ} -/

#listInductive A : a,b,c

def L1 : Language A := s{w | ∃ n m, n > 0 ∧ w = (([.a]^(2*n)) * [.b,.a]) * ([.c]^((2*m)+1))}

def W : Word A := [.a,.a,.b,.a,.c]
#check Membership.mem

/-
This level is meant to introduce two very useful tactics.
Your inventory is on the right side of the screen. It contains all tactics, definitions and theorems
currently available and some explanation for each item.
-/
example : W ∈ L1 := by
  /- Try unfolding the definitions! -/
  unfold L1 W
  /-
  Now try the simp tactic, ideally using one of the definitions
  from your inventory!
  -/
  simp only [Membership.mem]
  exists 1, 0

/- vor simp only Branch und dann das was hier kommt -/
example : W ∈ L1 := by
  /- Try unfolding the definitions! -/
  unfold L1 W
  simp
  /- That didn't really help... Try using Membership.mem! -/
  simp [Membership.mem]
  /-
  Now your goal is to prove that there is a number n fulfilling some conditions.
  Specify n using `exists` followed by the number.
  -/
  exists 1
  /- Use constructor to prove the two sides of the conjunction. -/
  constructor
  . /- This is obvious. `simp` should do the trick. -/
    simp --only [Nat.lt_add_one]
  . /- Using `exists` with the right number will close the goal and finish the level! -/
    exists 0

theorem length_ge : w ∈ L1 -> w.length ≥ 2 := by
  unfold L1
  simp [Membership.mem]
  intro n gtz m w_eq
  rw [w_eq, Word.length_add, Word.length_add]
  have aux : [A.b,A.a].length = 2 := rfl
  --rw [aux]
  omega

/-
In this level we want to prove that ε ∉ L1.
To make this easier, you can make use of the fact that the length of all Words from L1 must be greater than 2.
You can find this theorem in your theorems tab.
-/
theorem epsilon_not_mem : w ∈ L1 -> w ≠ [] := by
  intro w_mem
  /-
  das have ding vielleicht mit let definieren, damit es automatisch geintrot wird
  -/
  have w_length : w.length ≥ 2 := length_ge w_mem
  unfold L1 at w_mem
  simp only [Membership.mem, gt_iff_lt, exists_and_left] at w_mem
  intro contra
  rw [contra] at w_length
  contradiction

--theorem starts_with_a : w ∈ L


namespace FALevels

#listInductive Q : q0,q1,q2,q3,q4,q5,q6,q7

def M := DFA[Q; A; Delta: (q0,a,q1), (q1,a,q2), (q2,a,q3), (q3,a,q2), (q2,b,q4), (q4,a,q5), (q5,c,q6), (q6,c,q7), (q7,c,q6); q0: q0; F: q6]

/-
After you (hopefully) had some fun constructing a DFA, let's move on to some proofs!
The following levels revolve around the DFA M. You can look at its definition in the definition tab
on the right side of your screen. M is a DFA recognizing the language L1.
-/

/-
M does not recognize the empty word ε. When looking at the drawing of M's transition function,
this is sort of obvious. But we will prove it anyway.
-/
theorem not_empty_of_mem_language (w : Word A) (w_mem : w ∈ M.Language) : w ≠ [] := by
  unfold DFA.Language at w_mem
  simp only [Membership.mem] at w_mem
  rcases w_mem with ⟨qf, dw_eq, qf_mem⟩
  intro w_eq
  rw [w_eq] at dw_eq
  unfold DFA.δ_word at dw_eq
  change qf ∈ [.q6] at qf_mem
  rw [List.mem_singleton] at qf_mem
  rw [qf_mem] at dw_eq
  contradiction

theorem first_symbol_of_mem_language (w : Word A) (w_mem : w ∈ M.Language) : ∃ v, w = .a::v := by
  cases eq : w with
  | nil => exact absurd eq (not_empty_of_mem_language w w_mem)
  | cons σ v =>
    unfold DFA.Language at w_mem
    simp only [Membership.mem] at w_mem
    rcases w_mem with ⟨qf, dw_eq, qf_mem⟩
    rw [eq, DFA.delta_word_eq_some_iff] at dw_eq
    rcases dw_eq with ⟨p, d_eq, dv_eq⟩
    exists v
    cases σ with
    | a => rfl
    | _ => contradiction

/- für interaktiven lückenbeweis? -/
theorem last_symbol_of_mem_language (w : Word A) (w_mem : w ∈ M.Language) : ∃ v, w = v*[.c] := by
  cases eq : w with
  | nil =>
    false_or_by_contra
    apply not_empty_of_mem_language w
    . assumption
    . assumption
  | cons σ u =>
    unfold DFA.Language at w_mem
    simp only [Membership.mem] at w_mem
    rcases w_mem with ⟨qf, dw_eq, qf_mem⟩
    have := M.last_symbol_of_mem_prefixes M.q0 qf w (by grind) dw_eq
    rcases this with ⟨w',σ', w_eq, mem_prfx⟩
    change qf ∈ [.q6] at qf_mem
    rw [List.mem_singleton] at qf_mem
    have prfx_eq : M.state_prefixes .q6 = [.c] := by decide
    rw [qf_mem, prfx_eq, List.mem_singleton] at mem_prfx
    exists w'
    rw [← eq, w_eq, mem_prfx]

end FALevels

#listInductive Q : q0,q1

def TestDelta : Q -> A -> Option Q := (function_from_pairs [((Q.q0,A.a),.q1)]).curry

def M1 : DFA Q A := by
  constructor
  . exact TestDelta
  . exact .q0
  . exact []

def M2 : TotalDFA (Option Q) A := by
  let M := DFA[Q; A; Delta: (q0,a,q1); q0: q0; F:]
  exact M.to_totalDFA

def M3 : TotalDFA (Option Q) A := by
  exact TotalDFA[Q; A; Delta: (q0,a,q1); q0: q0; F:]

set_option trace.Meta.Tactic true

def M4 : TotalDFA (Option Q) A := by
  totalDFA Q; A; Delta: (q0,a,q1); q0: q0; F: q0 --- GÄNSEHOSEN
