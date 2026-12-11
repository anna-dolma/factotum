import FormaleSystemeInLean.Lecture4
import Factotum.DFA.Lemmas

/-
to do:
- cases (mit inductive type)
-/

variable {Q : Type u} {Sigma : Type v} [Fintype Q] [Fintype Sigma]

/-
the following examples demonstrate how to use the theorem `DFA.delta_word_concat` which can be found in `Factotum/DFA/Lemmas.lean`.
-/

example (M : DFA Q Sigma) (v w : Word Sigma) (q1 q2 : Q) (dv : M.δ_word M.q0 v = some q1) (dw : M.δ_word q1 w = some q2) (q2_mem : q2 ∈ M.F) : v*w ∈ M.Language := by
  exists q2
  constructor
  . have aux := M.delta_word_concat v w M.q0 q1 dv
    rwa [aux]
  . assumption

example (M : DFA Q Sigma) (w : Word Sigma) (a : Sigma) (q qf : Q) (dw : M.δ_word M.q0 w = some q) (da : M.δ q a = some qf) (qf_mem : qf ∈ M.F) : w*[a] ∈ M.Language := by
  exists qf
  constructor
  . have aux := M.delta_word_concat w [a] M.q0 q dw
    /- now we can use `aux`... -/
    rw [aux]
    /- ...and another DFA lemma -/
    rw [DFA.delta_word_eq_some_iff]
    exists qf
  . assumption

/- the previous example also works without `DFA.delta_word_eq_some_iff` -/
example (M : DFA Q Sigma) (w : Word Sigma) (a : Sigma) (q qf : Q) (dw : M.δ_word M.q0 w = some q) (da : M.δ q a = some qf) (qf_mem : qf ∈ M.F) : w*[a] ∈ M.Language := by
  exists qf
  constructor
  . have aux := M.delta_word_concat w [a] M.q0 q dw
    rw [aux]
    unfold DFA.δ_word
    simp only [da, Option.bind_some]
    rfl
  . assumption
