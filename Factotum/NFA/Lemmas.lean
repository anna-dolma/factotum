import FormaleSystemeInLean.Lecture4
import Factotum.LanguageLemmas

variable {Q : Type u} {Sigma : Type v} [Fintype Q] [Fintype Sigma]


theorem NFA.delta_word_concat (nfa : NFA Q Sigma) (v w : Word Sigma) (R : List Q) : nfa.δ_word R (v*w) = nfa.δ_word (nfa.δ_word R v) w := by
  induction v generalizing R with
  | nil => rw [concat_epsilon]; rfl
  | cons a v ih =>
    change nfa.δ_word R (a :: v*w) = nfa.δ_word (nfa.δ_word R (a :: v)) w
    conv => lhs; unfold NFA.δ_word
    specialize ih (R.flatMap (nfa.δ · a))
    conv => rhs; lhs; unfold NFA.δ_word
    exact ih

theorem NFA.eq_self_of_nil_run (nfa : NFA Q Sigma) (q1 q2 : Q) (r : nfa.Run q1 q2 []) : q1 = q2 := by
  have := run_imp_mem_δ nfa q1 q2 [q1] [] r (by grind)
  simp only [NFA.δ_word, List.mem_cons, List.not_mem_nil, or_false] at this
  symm; assumption

theorem NFA.delta_word_empty (nfa : NFA Q Sigma) (w : Word Sigma) : nfa.δ_word [] w = [] := by
  induction w with
  | nil => rfl
  | cons a v ih =>
    unfold δ_word
    rwa [List.flatMap_nil]

theorem NFA.delta_word_subset (nfa : NFA Q Sigma) (w : Word Sigma) (R R' : List Q) (sub : R' ⊆ R) (q : Q) : q ∈ nfa.δ_word R' w -> q ∈ nfa.δ_word R w := by
  induction w generalizing R' R with
  | nil =>
    unfold NFA.δ_word; apply sub
  | cons a v ih =>
    unfold NFA.δ_word
    grind

theorem NFA.run_of_run (nfa : NFA Q Sigma) (w : Word Sigma) (a : Sigma) (q1 q2 q3 : Q) (q2_mem : q2 ∈ nfa.δ q1 a) (r : nfa.Run q1 q3 (a::w)) : ∃ (_: nfa.Run q2 q3 w), True := by
  cases w with
  | nil =>

    sorry
  | cons b v =>
    sorry

theorem NFA.trans_run (nfa : NFA Q Sigma) (v w : Word Sigma) (q1 q2 q3 : Q) (r1 : nfa.Run q1 q2 v) (r2 : nfa.Run q2 q3 w) : ∃ (_: nfa.Run q1 q3 (v * w)), True := by
  induction v generalizing q1 with
  | nil =>
    sorry
  | cons a u ih =>

    have aux := run_imp_mem_δ nfa q1 q2 [q1] (a::u) r1 (by grind)

    have aux2 : nfa.δ q1 a ≠ [] := by
      intro contra
      have := nfa.delta_word_empty u
      unfold δ_word at aux
      simp at aux
      grind

    rw [List.ne_nil_iff_exists_cons] at aux2
    rcases aux2 with ⟨q, _, eq⟩


    /-
    idea: specialize ih with q ∈ nfa.δ q1 a
    - if nfa.δ q1 a is empty, then
    -/

    sorry

theorem NFA.cyclic_run (nfa : NFA Q Sigma) (R : List Q) (w : Word Sigma) (n : Nat) : nfa.δ_word R w = R -> nfa.δ_word R (w^n) = R := by
  intro mem_delta
  induction n with
  | zero => rfl
  | succ n ih =>
    change nfa.δ_word R (w * w^n) = R
    rw [delta_word_concat]
    rw [mem_delta]
    assumption
