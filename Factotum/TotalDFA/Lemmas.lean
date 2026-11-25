import FormaleSystemeInLean.Lecture4
import Factotum.LanguageLemmas
import Factotum.Basic

variable {Q : Type u} {Sigma : Type v} [DecidableEq Q] [Fintype Q] [Fintype Sigma]

theorem TotalDFA.delta_word_concat {Sigma : Type u} {Q : Type v} [Fintype Q] [Fintype Sigma] (M : TotalDFA Q Sigma) (v w : Word Sigma) (q : Q) : M.δ_word q (v*w) = M.δ_word (M.δ_word q v) w := by
  induction v generalizing q with
  | nil => rfl
  | cons a v' ih =>
    have aux : (a::v') * w = a::(v'*w) := by rfl
    rw [aux]
    conv => lhs; unfold TotalDFA.δ_word
    conv => rhs; conv => arg 2; unfold TotalDFA.δ_word
    specialize ih (M.δ q a)
    exact ih

omit [DecidableEq Q] in
theorem TotalDFA.cyclic_run (M : TotalDFA Q Sigma) (q : Q) (w : Word Sigma) : M.δ_word q w = q ↔ ∀ n, M.δ_word q (w^n) = q := by
  constructor
  . intro mem_delta n
    induction n with
    | zero => rfl
    | succ n ih =>
      change M.δ_word q (w * w^n) = q
      rw [delta_word_concat, mem_delta]
      assumption
  . intro dw_eq
    specialize dw_eq 1
    rw [Word.first_power] at dw_eq
    assumption

theorem TotalDFA.mem_kstar_of_cycle (M : TotalDFA Q Sigma) (q : Q) (w : Word Sigma) : M.δ_word q w = q -> w ∈ s{w}* := by
  intro dw_eq
  rw [cyclic_run] at dw_eq
  sorry

def TotalDFA.PredState (M : TotalDFA Q Sigma) (q q' : Q) : Prop :=
  ∃ σ, M.δ q' σ = q

def TotalDFA.pred_states (M : TotalDFA Q Sigma) (q : Q) : List Q :=
  Fintype.elems.filter (fun p => Fintype.elems.any (fun a => M.δ p a = q))

def TotalDFA.state_prefixes (M : TotalDFA Q Sigma) (q : Q) : List Sigma :=
  Fintype.elems.filter (fun a => Fintype.elems.any (fun p => M.δ p a = q))

--def TotalDFA.state_suffixes (M : TotalDFA Q Sigma) (q : Q) : List Sigma :=
  --Fintype.elems.filterMap (fun a => M.δ q a)

theorem TotalDFA.mem_pred_states (M : TotalDFA Q Sigma) (q q' : Q) : q' ∈ M.pred_states q ↔ M.PredState q q' := by
  unfold pred_states PredState
  simp only [List.mem_filter, List.any_eq_true, decide_eq_true_eq]
  constructor
  . grind
  . intro h
    constructor
    . exact Fintype.complete q'
    . rcases h with ⟨σ, d_eq⟩
      exists σ
      exact ⟨Fintype.complete σ, d_eq⟩

theorem TotalDFA.exists_pred_of_mem_prefixes (M : TotalDFA Q Sigma) (q : Q) (σ : Sigma) : σ ∈ M.state_prefixes q -> ∃ q', M.δ q' σ = q := by
  unfold state_prefixes
  simp only [List.mem_filter, List.any_eq_true, decide_eq_true_eq, and_imp, forall_exists_index]
  grind

theorem TotalDFA.unique_pred_of_singleton_prefix (M : TotalDFA Q Sigma) (q : Q) (σ : Sigma) : M.state_prefixes q = [σ] -> ∀ q' σ', M.δ q' σ' = q -> σ' = σ := by
  intro pref q' σ' eq
  suffices sig'_mem : σ' ∈ M.state_prefixes q by
    rw [pref, List.mem_singleton] at sig'_mem
    assumption
  unfold state_prefixes
  simp only [List.mem_filter, List.any_eq_true, decide_eq_true_eq]
  constructor
  . exact Fintype.complete σ'
  . exists q'; exact ⟨Fintype.complete q', eq⟩

theorem TotalDFA.last_symbol_of_prefix (M : TotalDFA Q Sigma) (q1 q2 : Q) (w : Word Sigma) (σ : Sigma) (ne_nil : w ≠ []) : M.δ_word q1 w = q2 -> M.state_prefixes q2 = [σ] -> ∃ w', w = w'*[σ] := by
  intro delta_eq pref_eq
  rw [cons_has_last] at ne_nil
  rcases ne_nil with ⟨w', σ', w_eq⟩
  exists w'
  have aux := delta_eq
  rw [w_eq, delta_word_concat] at delta_eq
  unfold TotalDFA.δ_word at delta_eq
  unfold TotalDFA.δ_word at delta_eq

  sorry

theorem TotalDFA.prefix_of_delta_w_eq (M : TotalDFA Q Sigma) (q1 q2 : Q) (w : Word Sigma) (σ : Sigma) : M.δ_word q1 (w*[σ]) = q2 -> σ ∈ M.state_prefixes q2 := by
  intro delta_eq
  unfold state_prefixes
  simp only [List.mem_filter, List.any_eq_true, decide_eq_true_eq]
  constructor
  . exact Fintype.complete σ
  . exists M.δ_word q1 w
    constructor
    . exact Fintype.complete (M.δ_word q1 w)
    . simp only [delta_word_concat, δ_word] at delta_eq
      assumption

theorem TotalDFA.mem_pred_of_last_symbol (M : TotalDFA Q Sigma) (q1 q2 : Q) (w : Word Sigma) (σ : Sigma) : M.δ_word q1 (w*[σ]) = q2 -> M.δ_word q1 w ∈ M.pred_states q2 := by
  intro delta_eq
  unfold pred_states
  simp only [List.mem_filter, List.any_eq_true, decide_eq_true_eq]
  constructor
  . exact Fintype.complete (M.δ_word q1 w)
  . exists σ
    constructor
    . exact Fintype.complete σ
    . simp only [delta_word_concat, δ_word] at delta_eq
      assumption


def LanguageFrom (M : TotalDFA Q Sigma) (q : Q) : Language Sigma :=
  fun w => M.δ_word q w ∈ M.F

def LanguageTo (M : TotalDFA Q Sigma) (q : Q) : Language Sigma :=
  fun w => M.δ_word M.q0 w = q

def LanguageBetween (M : TotalDFA Q Sigma) (q1 q2 : Q) : Language Sigma :=
  fun w => M.δ_word q1 w = q2

def ReachableState (M : TotalDFA Q Sigma) (q q' : Q) : Prop :=
  ∃ w, M.δ_word q w = q'
