import Factotum.TotalDFA.Elab
import Factotum.DFA.Elab
import Factotum.Basic
import Factotum.TotalDFA.Lemmas
import Factotum.TotalDFA.WordPath
import Factotum.TestWords

section Task2

-- Idee: spielerin auffordern, im editor mode Q und Sigma selbst zu definieren
-- (mit vorgegebenen namen), falls das geht
inductive Sigma22 | a | b | c deriving DecidableEq, Repr
#instFintype Sigma22 : a, b, c
inductive Q22 | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | q9 | q10 | q11 | q12 deriving DecidableEq, Repr

instance : Fintype Q22 where
  elems := [.q0, .q1, .q2, .q3, .q4, .q5, .q6, .q7, .q8, .q9, .q10, .q11,.q12]
  complete := by
    intro z; cases z <;> decide

def even_as : Language Sigma22 := s{w | ∃ n > 0, w = [.a]^(2*n)}
def uneven_cs : Language Sigma22 := s{w | ∃ n, w = [.c]^(2*n+1)}
def L_1 : Language Sigma22 := (even_as * s{[.b,.a]}) * uneven_cs

def mem_words : List (Word Sigma22) := [[.a,.a,.b,.a,.c], [.a,.a,.b,.a,.c,.c,.c]]
def nmem_words : List (Word Sigma22) := [[], [.a,.b,.a,.c], [.a], [.a,.a,.b,.a], [.b,.a], [.a,.a,.b,.a,.c], [.a,.b,.a,.c,.c]]

def M := TotalDFA[Q22; Sigma22; Delta: (q0,a,q1), (q1,a,q2), (q2,a,q3), (q3,a,q2), (q2,b,q4), (q4,a,q5), (q5,c,q6), (q6,c,q7), (q7,c,q6); q0: q0; F: q6]

theorem last_c (w : Word Sigma22) : M.δ_word M.q0 (w*[.c]) = some .q6 -> M.δ_word M.q0 w = some .q5 ∨ M.δ_word M.q0 w = some .q7 := by
  intro delta_eq
  have preds : M.pred_states (some .q6) = [some .q5, some .q7] := by decide
  have aux := TotalDFA.mem_pred_of_last_symbol M M.q0 (some .q6) w .c delta_eq
  grind

theorem nil_nmem : w ∈ M.Language -> w ≠ [] := by
  intro mem contra
  unfold TotalDFA.Language at mem
  cases eq : w with
  | nil =>
    unfold TotalDFA.δ_word at mem
    simp [eq, Membership.mem] at mem
    contradiction
  | cons σ v => grind

/- L_1 = {a^n ba c^m | m,n > 0, n ist gerade und m ist ungerade} -/
theorem task2_2 : ∃ (M : TotalDFA (Option Q22) Sigma22), (M.test_words mem_words) ∧
  (!M.test_words nmem_words) ∧ ∀ w ∈ M.Language, ∃ w', w = w'*[.c] := by
  exists M
  constructor
  . decide
  . constructor
    . decide
    . intro w w_mem
      have ne_nil : w ≠ [] := nil_nmem w_mem
      rw [cons_has_last] at ne_nil
      rcases ne_nil with ⟨w', σ, w_eq⟩
      exists w'
      rw [w_eq] at w_mem
      unfold TotalDFA.Language at w_mem
      simp [Membership.mem] at w_mem
      change (M.δ_word M.q0 (w' * [σ])) ∈ [some .q6] at w_mem
      rw [List.mem_singleton] at w_mem
      have aux := M.unique_pred_of_singleton_prefix (some .q6) .c (by decide)
      rw [TotalDFA.delta_word_concat] at w_mem
      unfold TotalDFA.δ_word at w_mem
      unfold TotalDFA.δ_word at w_mem
      specialize aux (M.δ_word M.q0 w') σ w_mem
      rw [aux] at w_eq
      exact w_eq

theorem del_none : ∀ x, M.δ_word none x = none := by
  intro x
  induction x with
  | nil =>
    trivial
  | cons σ v ih =>
    unfold TotalDFA.δ_word
    have : M.δ none σ = none := rfl
    rw [this]
    exact ih

theorem M_lang_first : ∀ w ∈ M.Language, ∃ v, w = .a::v := by
  intro w w_mem
  unfold TotalDFA.Language at w_mem
  simp only [Membership.mem] at w_mem
  cases w with
  | nil => simp only [TotalDFA.δ_word] at w_mem; contradiction
  | cons σ w =>
    exists w

    have sig_eq : σ = .a := by
      apply Classical.byContradiction
      intro contra
      cases eq : σ with
      | c =>
        rw [eq] at w_mem
        simp only [TotalDFA.δ_word] at w_mem
        have del_eq : M.δ M.q0 Sigma22.c = none := rfl
        rw [del_eq] at w_mem
        have := del_none w
        change (M.δ_word none w) ∈ M.F at w_mem
        have : M.F = [some .q6] := rfl
        rw [this, List.mem_singleton] at w_mem
        grind
      | b =>
        rw [eq] at w_mem
        simp only [TotalDFA.δ_word] at w_mem
        have del_eq : M.δ M.q0 Sigma22.b = none := rfl
        rw [del_eq] at w_mem
        have := del_none w
        change (M.δ_word none w) ∈ M.F at w_mem
        have : M.F = [some .q6] := rfl
        rw [this, List.mem_singleton] at w_mem
        grind
      | a => contradiction

    rw [sig_eq]

/- das geht vllt. für tutorial level? (um cases zu lernen) -/
theorem len_ge_two (w : Word Sigma22) : M.δ_word M.q0 w = some .q2 -> w.length ≥ 2 := by
  intro dw_eq
  cases w with
  | nil => contradiction
  | cons σ₁ v =>
    cases v with
    | nil =>
      repeat unfold TotalDFA.δ_word at dw_eq
      cases σ₁ <;> contradiction
    | cons σ₂ v' => simp only [List.length_cons, ge_iff_le, Nat.le_add_left]

theorem first_letter (w : Word Sigma22) (w_cons : w ≠ []) : M.δ_word M.q0 w ≠ none -> ∃ v, w = .a::v := by
  intro neq
  cases w_eq : w with
  | nil => contradiction
  | cons σ v =>
    simp only [w_eq, TotalDFA.δ_word] at neq
    cases sig_eq : σ with
    | a => exists v
    | _ =>
      have : M.δ M.q0 σ = none := by
        rw [sig_eq]; rfl
      rw [this] at neq
      exact absurd (del_none v) neq

theorem first_letters (w : Word Sigma22) : M.δ_word M.q0 w = some .q2 -> ∃ v, w = .a::.a::v := by
  intro neq
  cases w_eq : w with
  | nil =>
    simp only [w_eq, TotalDFA.δ_word] at neq; contradiction
  | cons σ₁ v =>
    cases v_eq : v with
    | nil =>
      rw [w_eq, v_eq] at neq
      repeat unfold TotalDFA.δ_word at neq
      cases σ₁ <;> contradiction
    | cons σ₂ v' =>
      simp only [w_eq, TotalDFA.δ_word] at neq
      exists v'
      cases sig1_eq : σ₁ with
      | a =>
        rw [sig1_eq, v_eq, TotalDFA.δ_word] at neq
        change M.δ_word (M.δ (some .q1) σ₂) v' = some Q22.q2 at neq
        cases sig2_eq : σ₂ with
        | a => rfl
        | _ =>
          rw [sig2_eq] at neq
          change M.δ_word none v' = some Q22.q2 at neq
          have := del_none v'
          grind
      | _ =>
        have eq_none : M.δ M.q0 σ₁ = none := by
          rw [sig1_eq]; rfl
        rw [eq_none] at neq
        have := del_none v
        grind

theorem q2_words (w : Word Sigma22) : M.δ_word (some .q2) w = some .q2 → w ∈ s{[.a]}* := by
  induction w with
  | nil =>
    intro dw_eq
    exists 0
  | cons σ v ih =>
    intro h
    have w_eq : ∃ v', σ::v = .a::.a::v' := by sorry
    rcases w_eq with ⟨v', v_eq⟩
    have dv'_eq : M.δ_word (some .q2) v' = some .q2 := by sorry
    have sig_eq : σ = .a := by grind
    have dv_eq : M.δ_word (some .q2) v = some .q3 := by

      sorry

    sorry

theorem test (w : Word Sigma22) : M.δ_word M.q0 w = some .q2 ↔ ∃ n w', w = .a::.a::w' ∧ w' = [.a,.a]^n := by
  constructor
  . induction w with
    | nil =>
      intro h
      simp only [TotalDFA.δ_word] at h
      contradiction
    | cons σ v ih =>

      sorry
    /-
    have : M.δ_word M.q0 w ≠ none := by grind
    have w_prefix := first_letters w dw_eq
    rcases w_prefix with ⟨v, w_eq⟩
    exists v
    constructor
    . assumption
    . have dv_eq : M.δ_word (some .q2) v = some .q2 := by
        rw [w_eq] at dw_eq
        change M.δ_word M.q0 ([Sigma22.a,Sigma22.a] * v) = some Q22.q2 -- wait a minute...
        rw [TotalDFA.delta_word_concat]
        assumption
      have := (TotalDFA.cyclic_run M (some .q2) v).mp dv_eq

      sorry
    -/

  . sorry

theorem only_as : w ∈ LanguageTo M (some .q2) -> σ ∈ w -> σ = .a := by
  unfold LanguageTo
  intro w_mem
  simp only [Membership.mem] at w_mem
  cases w with
  | nil => contradiction
  | cons ρ v =>
    cases r_eq : ρ with
    | a =>
      apply Classical.byContradiction
      intro contra
      simp at contra
      rcases contra with ⟨l, neq⟩
      rcases l with inl | inr
      . contradiction
      .
        have aux := concat_from_mem (σ := σ) (ρ::v) (by grind)
        rcases aux with ⟨x, y, eq⟩
        rw [eq] at w_mem
        have aux2 : M.δ_word M.q0 (x * (σ :: y)) = M.δ_word (M.δ_word M.q0 x) (σ::y) := by sorry
        -- idee: δ_word x = some q (sonst wäre nicht am ende some)
        -- aber weil σ != a, muss danach none rauskommen, also am ende auch none
        have aux3 : M.δ_word M.q0 x ≠ none := by
          intro contra
          rw [contra] at aux2
          rw [aux2] at w_mem
          have := del_none (σ::y)
          grind
        rw [Option.ne_none_iff_exists] at aux3
        rcases aux3 with ⟨q', dx_eq⟩
        rw [aux2, ← dx_eq] at w_mem
        unfold TotalDFA.δ_word at w_mem
        have eq_none : M.δ (some q') σ = none := by

          sorry
        sorry
    | b =>
      have db_eq : M.δ M.q0 Sigma22.b = none := by rfl
      simp [r_eq, TotalDFA.δ_word, db_eq] at w_mem
      have := del_none v
      grind
    | c =>
      have dc_eq : M.δ M.q0 Sigma22.c = none := by rfl
      simp [r_eq, TotalDFA.δ_word, dc_eq] at w_mem
      have := del_none v
      grind

end Task2
