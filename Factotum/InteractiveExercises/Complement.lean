import Factotum.FAOperations.Complement
import Factotum.TotalDFA.Elab
import Factotum.DFA.Elab
import Factotum.FAToString
import Factotum.LanguageLemmas

/-
In the lecture about closure properties of regular languages you learned that
regular languages are closed under ∩, ∪, ∘, * and complement. The closure
under each of these operations was proven by constructing corresponding automata.

You can find some definitions and theorems about operations on finite automata in the
directory ../FAOperations. In Complement.lean there are two functions computing the complement
of a DFA and a TotalDFA.

In this exercise you will prove that the complement operation does not work on DFAs
without a total transition function. You will achieve this by giving a counterexample.
-/

section ComplementExample
/-
the following example demonstrates how to prove that a word is in the complement of some language.
-/

#listInductive A : a

/- L is the language of words consisting of an even number of as. -/
def L : Language A := fun w => ∃ n, w = [.a]^(2*n)

/-
to show that a word w is not in L, we need to prove that there is no natural number n
such that w = a^2n. instead we will prove this lemma stating that any word from L must have even length.
-/
theorem length_even_of_mem_L (w : Word A) : w ∈ L -> w.length % 2 = 0 := by
  unfold L
  rintro ⟨n, w_eq⟩
  induction n generalizing w with
  | zero =>
    simp only [Nat.mul_zero, Word.pow_zero] at w_eq
    /- can you finish this? -/
    sorry
  | succ n ih =>
    change w = [.a,.a] * [.a]^(2*n) at w_eq
    specialize ih ([.a]^(2*n)) rfl
    simp only [w_eq, Word.length_add, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.add_mod_left]
    /- the last step is easy! -/
    sorry

example : [.a,.a,.a] ∈ L.complement := by
  /-
  A word is in the complement of a language L iff it is not in L.
  -/
  rw [Language.mem_complement_iff]
  /-
  We assume that aaa is in L for a proof by contradiction.
  -/
  intro mem
  /- now we can use the lemma! -/
  have := length_even_of_mem_L [.a,.a,.a] mem
  contradiction

end ComplementExample

/-
Now, your task is to construct a DFA M using the states Q and alphabet S defined below
and to show that switching M's final and non-final states does not result in a DFA
recognizing the complement of M's language.
-/

/-  you can change the states and the alphabet of your DFA -/
#listInductive Q : q0,q1,q2
#listInductive S : a,b,c

def M : DFA Q S := sorry-- DFA[Q; S; Delta: (q0,a,q1),(q1,b,q2); q0: q0; F: q2]

/-
you can print M and M.Complement using `#eval M` and `#eval M.Complement`!
-/

theorem DFA.complement_language_ne : ∃ (M : DFA Q S), M.Language.complement ≠ M.Complement.Language := by
  exists M
  intro eq

  /-
  choose a word that is in the complement of M.Language but not recognized by M.Complement!
  -/
  let w : Word S := sorry

  have mem : w ∈ M.Language.complement := by
    rw [Language.mem_complement_iff]
    /-
    hint: you can compute the value of M.δ_word .q0 w and prove the result by `decide`.
    -/
    rintro ⟨qf, dw_eq, qf_mem⟩
    sorry

  have nmem : w ∉ M.Complement.Language := by sorry

  rw [Set.ext_iff] at eq
  specialize eq w
  have := eq.mp mem
  sorry
