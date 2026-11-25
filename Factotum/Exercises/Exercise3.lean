import FormaleSystemeInLean.Lecture4
import Factotum.DFA.Lemmas

variable {Q : Type u} {Sigma : Type v} [Fintype Q] [Fintype Sigma] --(L : Language Sigma) (M : DFA Q Sigma) (lang_eq : M.Language = L)

--def L1 : Language Sigma := fun x => x ∈ L ∧ ¬∃y, y.length > 0 ∧ x*y ∈ L

--theorem task_b : ∃ (M1 : DFA Q Sigma), M1.Language = L1 := by sorry

#check Option.bind_eq_some_iff

def TerminatingFinalState (M : DFA Q Sigma) (f : Q) : Prop := ∀ a, M.δ f a = none

instance [DecidableEq Q] (M : DFA Q Sigma) (f : Q) : Decidable (TerminatingFinalState M f) := by
  let t := (Fintype.elems.map (M.δ f ·)).all (· == none)
  have aux : t ↔ TerminatingFinalState M f := by
    unfold TerminatingFinalState t
    simp only [Option.beq_none, List.all_map, List.all_eq_true, Function.comp_apply, Option.isNone_iff_eq_none]
    constructor
    . intro h a; specialize h a (Fintype.complete a); exact h
    . intro h a _; specialize h a; exact h
  exact decidable_of_bool t aux

theorem task_b [DecidableEq Q] (M : DFA Q Sigma) : ∃ (M' : DFA Q Sigma), M'.Language = fun x => x ∈ M.Language ∧ ¬∃y, y.length > 0 ∧ x*y ∈ M.Language := by
  --let F' := M.F.filter fun q => TerminatingFinalState M q
  let δ' : Q -> Sigma -> Option Q := fun q a => if q ∈ M.F then none else M.δ q a
  let M' := DFA.mk δ' M.q0 M.F

  have M'_delta_eq (q r : Q) (w : Word Sigma) : M'.δ_word q w = some r -> M.δ_word q w = some r := by
    intro dw_eq
    induction w generalizing q with
    | nil => exact dw_eq
    | cons a v ih =>
      simp only [DFA.δ_word] at *
      rw [Option.bind_eq_some_iff] at *
      rcases dw_eq with ⟨p, da_eq, dv_eq⟩
      specialize ih p dv_eq
      exists p
      constructor
      . grind
      . exact ih

  exists M'
  apply Set.ext
  intro w
  constructor
  . intro w_mem
    simp only [Membership.mem]
    constructor
    . unfold DFA.Language at *
      simp only [Membership.mem] at w_mem
      rcases w_mem with ⟨qf, delta_eq, qf_mem⟩
      exists qf
      constructor
      . --unfold DFA.δ_word at *
        induction w generalizing qf with
        | nil => sorry
        | cons a v ih =>


          sorry
      . sorry
    . intro contra
      rcases contra with ⟨x, x_len, qf', dw_eq', qf'_mem⟩
      unfold DFA.Language at w_mem
      simp only [Membership.mem] at w_mem
      rcases w_mem with ⟨qf, dw_eq, qf_mem⟩
      have aux' : M.δ_word M.q0 w = some qf := by

        sorry
      have aux := DFA.delta_word_concat M w x M.q0 qf aux'
      -- wenn M das wort w*x akzeptiert, muss M' das wort aber verwerfen, weil x in endzustand anfängt?
      sorry
  . intro w_mem
    unfold DFA.Language at *
    simp only [Membership.mem] at *
    rcases w_mem with ⟨w_mem, cond⟩
    rcases w_mem with ⟨qf, dw_eq, qf_mem⟩
    exists qf

    sorry

#check Classical.propDecidable

theorem task_b' [DecidableEq Q] (M : DFA Q Sigma) : ∃ (M' : DFA Q Sigma), M'.Language = fun x => x ∈ M.Language ∧ ¬∃y, y.length > 0 ∧ x*y ∈ M.Language := by
  --let F' := M.F.filter fun q => TerminatingFinalState M q
  let F' := M.F.filter fun q => (
      have := Classical.propDecidable (¬∃y qf, M.δ_word q y = some qf ∧ qf ∈ M.F)
      decide (¬∃y qf, M.δ_word q y = some qf ∧ qf ∈ M.F)
  )
  let M' := DFA.mk M.δ M.q0 F'

  have M'_delta_eq (q r : Q) (w : Word Sigma) : M'.δ_word q w = some r -> M.δ_word q w = some r := by
    intro dw_eq
    induction w generalizing q with
    | nil => exact dw_eq
    | cons a v ih =>
      simp only [DFA.δ_word] at *
      rw [Option.bind_eq_some_iff] at *
      rcases dw_eq with ⟨p, da_eq, dv_eq⟩
      specialize ih p dv_eq
      exists p

  have test (q r : Q) (w : Word Sigma) : M'.δ_word q w = M.δ_word q w := by
    induction w generalizing q with
    | nil => rfl
    | cons a v ih =>
      simp only [DFA.δ_word] at *
      cases M'.δ q a with
      | none => rfl
      | some p =>
        specialize ih p
        grind

  exists M'
  apply Set.ext
  intro w
  constructor
  . intro w_mem
    simp only [Membership.mem]
    constructor
    . unfold DFA.Language at *
      simp only [Membership.mem] at w_mem
      rcases w_mem with ⟨qf, delta_eq, qf_mem⟩
      exists qf
      constructor
      . specialize M'_delta_eq M.q0 qf w delta_eq; exact M'_delta_eq
      . change qf ∈ M'.F at qf_mem; simp [M', F'] at qf_mem; exact qf_mem.left
    . intro contra
      rcases contra with ⟨x, x_len, qf', dw_eq', qf'_mem⟩
      unfold DFA.Language at w_mem
      simp only [Membership.mem] at w_mem
      rcases w_mem with ⟨qf, dw_eq, qf_mem⟩
      have aux' : M.δ_word M.q0 w = some qf := M'_delta_eq M.q0 qf w dw_eq
      have aux := M.delta_word_concat w x M.q0 qf aux'
      rw [aux] at dw_eq'
      change qf ∈ F' at qf_mem
      unfold F' at qf_mem
      simp at qf_mem
      have x_eq : ∃ b x', x = b::x' := List.exists_cons_of_length_pos x_len
      rcases x_eq with ⟨b, x', x_eq⟩
      simp [x_eq, DFA.δ_word] at dw_eq'

      sorry
  . intro w_mem
    unfold DFA.Language
    simp only [Membership.mem, gt_iff_lt, not_exists, not_and] at *
    rcases w_mem with ⟨w_mem, cond⟩
    unfold DFA.Language at w_mem
    rcases w_mem with ⟨qf, dw_eq, qf_mem⟩
    exists qf
    constructor
    . specialize test M.q0 qf w
      have aux : M'.q0 = M.q0 := rfl
      rw [aux, test]
      exact dw_eq
    . change qf ∈ F'
      unfold F'
      simp only [List.mem_filter, decide_eq_true_eq]
      constructor
      . exact qf_mem
      . intro contra
        sorry
