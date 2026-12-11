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
def M : DFA Q A := sorry

/-
(╯°□°）╯︵ ┻━┻
-/

def L1_words : List String := ["o","i","i.o","o.i","o.i.o.o","i.o.o.i.i","i.o.o.i.o.i.i.o.o.i.o.o","i.i.i","o.o.o.o.o.i.o.o","i.o.o.o.o.i.o"]
def not_L1_words : List String := ["o.o","i.i","o.o.i.i","o.i.o.i","i.o.i","i.o.o.i.i","o.i.o.o.o","i.i.i.i","o.i.i.i.i.o.i.i.o.o.o.o"]

/- uncomment these statements to test your DFA! -/
--#eval M.test_strings L1_words "."     -- should be `true`!
--#eval M.test_strings not_L1_words "." -- should be `false`!

/-
this time, the theorems make use of a predefined DFA M' recognizing L₂.
try to construct your own DFA before doing these exercises!
-/

section exercises

def M' : DFA Q A := DFA[Q; A;
  Delta: (q0,o,q1),(q1,o,q0),(q0,i,q2),(q2,i,q0),(q1,i,q4),(q2,o,q6),
  (q3,i,q0),(q3,o,q6),(q4,o,q3),(q4,i,q5),(q6,o,q3),(q6,i,q5),
  (q5,i,q4),(q5,o,q0);
  q0: q0; F: q1,q2,q4,q6]

/- `uneven_os` is the language of words consisting of an uneven number of os. -/
def uneven_os : Language A := s{w | ∃ n, w = [.o]^(2*n + 1)}

/- this is just for convenience / legibility... -/
theorem mem_uneven_os (w : Word A) : w ∈ uneven_os ↔ ∃ n, w = [A.o]^(2*n + 1) := by rfl

/-
looking at the transition function of M', we find that there is a transition from q0 to q1 with o and back.
so when reading a word consisting only of os, M' will only go back and forth between q0 and q1.
after reading an uneven number of os, M' is always in q1.

for an example of the `induction` tactic refer to TacticTutorial.lean.
-/
theorem delta_word_eq_of_mem_uneven_os (w : Word A) : w ∈ uneven_os -> M'.δ_word M'.q0 w = some .q1 := by
  rw [mem_uneven_os]
  /- we use `simp` to change the quantifier because ∀ is easier to work with -/
  simp only [forall_exists_index]
  intro n w_eq
  induction n generalizing w with
  | zero =>
    /- in this case w = o. -/
    simp only [Nat.mul_zero, Nat.zero_add, Word.first_power] at w_eq
    /- this should be easy since there is only one transition... -/
    sorry
  | succ n ih =>

    /-
    we can only apply the induction hypothesis `ih` to words that are exactly `[.o]^(2*n+1)`.
    the word w for which we want to prove that `M'.δ_word M'.q0 w = some Q.q1` can be split in a way
    that will allow us to apply `ih` to one part of it:
    -/
    have aux : w = ([.o]^(2*n+1)) * [.o]^2 := by
      rw [w_eq]
      change [A.o] ^ (2*n + 2 + 1) = ([A.o]^(2 * n + 1)) * ([A.o]^2)
      rw [Nat.add_assoc, Nat.add_comm 1 2, Word.add_exp]

    /- now we can use `ih` -/
    specialize ih ([.o]^(2*n+1)) rfl

    /-
    by `ih` we know that reading the first part of w, [A.o]^(2*n + 1), M' ends up in q1.
    the remainder of w is [.o]^2 (which is the same as [.o,.o]).
    -/
    have aux2 := M'.delta_word_concat ([.o]^(2*n+1)) ([.o]^2) M'.q0 .q1 ih

    /- now you should use the auxiliary results! -/

    sorry

/-
using the previous theorem `delta_word_eq_of_mem_uneven_os`, we can easily conclude that
the language `uneven_os` is a subset of the language recognized by M'.
-/
example : w ∈ uneven_os -> w ∈ M'.Language := by
  intro mem
  exists .q1
  constructor
  . /-
    hint: use `delta_word_eq_of_mem_uneven_os`! (if you are unsure how, look at hint #1 the section `further_hints`)
    -/
    sorry
  . sorry

example : [] ∉ M'.Language := by
  intro mem
  rcases mem with ⟨qf, dw_eq, qf_mem⟩
  unfold DFA.δ_word at dw_eq
  have F_eq : M'.F = [.q1,.q2,.q4,.q6] := rfl
  simp only [Option.some.injEq] at dw_eq
  /- can you finish the proof? -/
  sorry

/-
das ist vllt. zu komplex für eine aufgabe
example (v w : Word A) (w_mem : w ∈ M'.Language) (σ : A) : w = v*[σ] -> v*[σ,σ] ∉ M'.Language := by
  intro w_eq mem
  change v * ([σ] * [σ]) ∈ M'.Language at mem
  rw [← Word.mul_assoc] at mem
  rcases w_mem with ⟨qf, dw_eq, qf_mem⟩
  rcases mem with ⟨qf2, dw_eq2, qf2_mem⟩
  rw [w_eq] at dw_eq
  have aux := M'.delta_word_concat (v * [σ]) [σ] M'.q0 qf dw_eq
  rw [aux] at dw_eq2
  have F_eq : M'.F = [.q1,.q2,.q4,.q6] := rfl
  simp only [F_eq, List.mem_cons, List.not_mem_nil, or_false] at qf_mem qf2_mem
  simp only [DFA.δ_word, Option.bind_fun_some] at dw_eq dw_eq2
  cases σ with
  | i =>
    rcases qf_mem <;>

    sorry
  | o =>
    sorry
-/

end exercises

section further_hints

/-
hint #1:
use the `apply` tactic!


-/

end further_hints

section solutions

/-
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
-/

end solutions
