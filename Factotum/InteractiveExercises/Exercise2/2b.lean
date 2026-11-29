import Factotum.DFA.Elab
import Factotum.DFA.Lemmas
import Factotum.TotalDFA.Elab
import Factotum.FAToString
import Factotum.TestWords

/-
L₂ = {w ∈ {0,1}* | ∃ i v, i ∈ {0,1}, w = vi and |w|ᵢ mod 2 = 1}

Task:
1) construct a DFA recognizing L₂
2) uncomment the #eval-statements below to test whether your DFA recognizes some selected words from L₁
   and rejects words not contained in L₁ (optional: try some other examples! (^:)
3) complete the proofs

If you are unsure how to construct a DFA, read the tutorial (Tutorial.lean)!
Before attempting to fill the `sorry`s in the proofs, you should read the tactics tutorial (unless you already know lean).
-/

/-
the #listInductive command defines inductive types Q and A which you should use for
the alphabet and states of your DFA. if you need more than seven states, just add them after q7.
you can name the states with any identifier you like.
-/
#listInductive A : i,o
#listInductive Q : q0,q1,q2,q3,q4,q5,q6,q7

/- replace `sorry` with your DFA! ^^ -/
--def M : DFA Q A := sorry

def M : DFA Q A := DFA[Q; A;
  Delta: (q0,o,q1),(q1,o,q0),(q0,i,q2),(q2,i,q0),(q1,i,q4),(q2,o,q6),
  (q3,i,q0),(q3,o,q6),(q4,o,q3),(q4,i,q5),(q6,o,q3),(q6,i,q5),
  (q5,i,q4),(q5,o,q0);
  q0: q0; F: q1,q2,q4,q6]

/-
(╯°□°）╯︵ ┻━┻
-/

def L1_words : List String := ["o","i","i.o","o.i","o.i.o.o","i.o.o.i.i","i.o.o.i.o.i.i.o.o.i.o.o","i.i.i","o.o.o.o.o.i.o.o","i.o.o.o.o.i.o"]
def not_L1_words : List String := ["o.o","i.i","o.o.i.i","o.i.o.i","i.o.i","i.o.o.i.i","o.i.o.o.o","i.i.i.i","o.i.i.i.i.o.i.i.o.o.o.o"]

/- uncomment these statements to test your DFA! -/
#eval M.test_strings L1_words "."     -- should be `true`!
#eval M.test_strings not_L1_words "." -- should be `false`!


def uneven_os : Language A := s{w | ∃ n, w = [.o]^(2*n + 1)}

theorem mem_uneven_os (w : Word A) : w ∈ uneven_os ↔ ∃ n, w = [A.o]^(2*n +1) := by rfl

theorem delta_word_eq_of_mem_uneven_os (w : Word A) : w ∈ uneven_os -> M.δ_word M.q0 w = some .q1 := by
  rw [mem_uneven_os]
  simp only [forall_exists_index]
  intro n w_eq
  induction n generalizing w with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Word.first_power] at w_eq
    rw [w_eq]
    decide
  | succ n ih =>

    have aux : w = ([.o]^(2*n+1)) * [.o]^2 := by
      rw [w_eq]
      change [A.o] ^ (2*n + 2 + 1) = ([A.o]^(2 * n + 1)) * ([A.o]^2)
      rw [Nat.add_assoc, Nat.add_comm 1 2, Word.add_exp]

    specialize ih ([.o]^(2*n+1)) rfl
    rw [aux]
    have := M.delta_word_concat ([.o]^(2*n+1)) ([.o]^2) M.q0 .q1 ih
    rw [this]
    decide

example : w ∈ uneven_os -> w ∈ M.Language := by
  unfold DFA.Language
  intro mem
  exists .q1
  constructor
  . apply delta_word_eq_of_mem_uneven_os; assumption
  . decide

example : [] ∉ M.Language := by
  intro mem
  rcases mem with ⟨qf, dw_eq, qf_mem⟩
  unfold DFA.δ_word at dw_eq
  have F_eq : M.F = [.q1,.q2,.q4,.q6] := rfl
  simp at dw_eq
  rw [F_eq, ← dw_eq] at qf_mem
  contradiction

theorem no_adjacent_final_states : ∀ qf σ, qf ∈ M.F -> ∃ qf', M.δ qf σ = some qf' ∧ qf' ∉ M.F := by
  intro qf σ qf_mem
  have F_eq : M.F = [.q1,.q2,.q4,.q6] := rfl
  rw [F_eq] at qf_mem
  simp at qf_mem
  cases σ with
  | i =>

    sorry
  | o =>
    sorry

example (v w : Word A) (w_mem : w ∈ M.Language) (σ : A) : w = v*[σ] -> v*[σ,σ] ∉ M.Language := by
  intro w_eq mem
  change v * ([σ] * [σ]) ∈ M.Language at mem
  rw [← Word.mul_assoc] at mem
  rcases w_mem with ⟨qf, dw_eq, qf_mem⟩
  rcases mem with ⟨qf2, dw_eq2, qf2_mem⟩
  rw [w_eq] at dw_eq
  have aux := M.delta_word_concat (v * [σ]) [σ] M.q0 qf dw_eq
  rw [aux] at dw_eq2
  cases σ with
  | i =>

    sorry
  | o =>
    sorry
