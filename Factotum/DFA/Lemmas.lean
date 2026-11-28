import FormaleSystemeInLean.Lecture4
import Factotum.LanguageLemmas

variable {Q : Type u} {Sigma : Type v} [Fintype Q] [Fintype Sigma]

namespace DFA

theorem delta_word_concat {Q : Type u} {Sigma : Type v} [Fintype Q] [Fintype Sigma] (M : DFA Q Sigma) (v w : Word Sigma) (q r : Q) (dv_eq : M.δ_word q v = some r) : M.δ_word q (v*w) = M.δ_word r w := by
  induction v generalizing q with
  | nil => simp only [DFA.δ_word, Option.some.injEq] at dv_eq; rw [dv_eq]; rfl
  | cons a u ih =>
    unfold DFA.δ_word at dv_eq
    rw [Option.bind_eq_some_iff] at dv_eq
    rcases dv_eq with ⟨q', da_eq, du_eq⟩
    specialize ih q' du_eq
    rw [← ih]
    change M.δ_word q (a :: u * w) = M.δ_word q' (u * w)
    conv => lhs; unfold DFA.δ_word
    grind

theorem delta_word_eq_none_of_prefix_none {Q : Type u} {Sigma : Type v} [Fintype Q] [Fintype Sigma] (M : DFA Q Sigma) (v w : Word Sigma) (q : Q) (dv_eq : M.δ_word q v = none) : M.δ_word q (v*w) = none := by
  induction v generalizing q with
  | nil => unfold δ_word at dv_eq; contradiction
  | cons a u ih =>
    unfold δ_word at dv_eq
    rw [Option.bind_eq_none_iff] at dv_eq
    change M.δ_word q ((a :: u) ++ w) = none
    unfold δ_word
    simp only [List.cons_append, Option.bind_eq_none_iff]
    intro p p_eq
    specialize dv_eq p p_eq
    specialize ih p dv_eq
    assumption

theorem delta_word_eq_some_iff (M : DFA Q Sigma) (a : Sigma) (v : Word Sigma) (q1 q2 : Q) : M.δ_word q1 (a::v) = q2 ↔ ∃ q3, M.δ q1 a = some q3 ∧ M.δ_word q3 v = q2 := by
  constructor
  . intro dw_eq
    unfold DFA.δ_word at dw_eq
    rw [Option.bind_eq_some_iff] at dw_eq
    rcases dw_eq with ⟨p, d_eq, dw_eq⟩
    exists p
  . rintro ⟨p,da_eq, dw_eq⟩
    unfold DFA.δ_word
    rw [Option.bind_eq_some_iff]
    exists p

def outgoing_symbols (M : DFA Q Sigma) (q : Q) : List Sigma :=
  Fintype.elems.filter (fun a => (M.δ q a).isSome)

theorem first_symbol_of_trans_from_start (M : DFA Q Sigma) (w : Word Sigma) (w_mem : w ∈ M.Language) (ne_nil : w ≠ []) : ∃ w' σ, w = σ::w' ∧ σ ∈ M.outgoing_symbols M.q0 := by
  rw [List.ne_nil_iff_exists_cons] at ne_nil
  rcases ne_nil with ⟨σ, w', w_eq⟩
  exists w', σ
  constructor
  . assumption
  . unfold outgoing_symbols
    simp only [List.mem_filter]
    unfold Language at w_mem
    simp only [Membership.mem] at w_mem
    rcases w_mem with ⟨qf, dw_eq, qf_mem⟩
    rw [w_eq, delta_word_eq_some_iff] at dw_eq
    constructor
    . exact Fintype.complete σ
    . grind

def state_prefixes [DecidableEq Q] (M : DFA Q Sigma) (q : Q) : List Sigma :=
  Fintype.elems.filter (fun a => Fintype.elems.any (fun p => M.δ p a = q))

theorem last_symbol_of_mem_prefixes [DecidableEq Q] (M : DFA Q Sigma) (q1 q2 : Q) (w : Word Sigma) (ne_nil : w ≠ []) : M.δ_word q1 w = some q2 -> ∃ w' σ, w = w'*[σ] ∧ σ ∈ M.state_prefixes q2 := by
  intro dw_eq
  rw [cons_has_last] at ne_nil
  rcases ne_nil with ⟨w', σ, w_eq⟩
  exists w', σ
  constructor
  . assumption
  . unfold state_prefixes
    simp only [List.mem_filter, List.any_eq_true, decide_eq_true_eq]
    constructor
    . exact Fintype.complete σ
    . rw [w_eq] at dw_eq

      have dw'_eq : M.δ_word q1 w' ≠ none := by
        intro eq_none
        cases w' with
        | nil => unfold δ_word at eq_none; contradiction
        | cons a v =>
          have := M.delta_word_eq_none_of_prefix_none (a::v) [σ] q1 eq_none
          grind

      rw [Option.ne_none_iff_exists] at dw'_eq
      rcases dw'_eq with ⟨p, p_eq⟩
      symm at p_eq
      have := M.delta_word_concat w' [σ] q1 p p_eq
      exists p
      constructor
      . exact Fintype.complete p
      . simp [dw_eq, δ_word] at this
        symm; assumption

theorem delta_word_eq_some_of_prefix_of_mem (M : DFA Q Sigma) (u v w : Word Sigma) (q1 q2 : Q) (dw_eq : M.δ_word q1 w = some q2) (w_eq : w = u*v) : ∃ q, M.δ_word q1 u = some q := by
  induction u generalizing q1 w with
  | nil => exists q1
  | cons a x ih =>
    unfold δ_word at dw_eq
    change w = a::(x*v) at w_eq
    simp [w_eq, Option.bind_eq_some_iff] at dw_eq
    rcases dw_eq with ⟨r, da_eq, dxv_eq⟩
    specialize ih (x*v) r dxv_eq rfl
    unfold δ_word
    grind

--theorem cons_mem_language_iff (M : DFA Q Sigma) (w : Word Sigma) (ne_nil : w ≠ []) : w ∈ M.Language ↔ ∃ v σ, w = v*[σ] ∧ ∃ q, M.δ q σ ∈ M.F := by sorry

end DFA
