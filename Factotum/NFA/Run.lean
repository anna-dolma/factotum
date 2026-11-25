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

theorem NFA.cyclic_run (nfa : NFA Q Sigma) (R : List Q) (w : Word Sigma) (n : Nat) : nfa.δ_word R w = R -> nfa.δ_word R (w^n) = R := by
  intro mem_delta
  induction n with
  | zero => rfl
  | succ n ih =>
    change nfa.δ_word R (w * w^n) = R
    rw [delta_word_concat]
    rw [mem_delta]
    assumption
