import FormaleSystemeInLean.Lecture4
import Factotum.Drafts
import Factotum.TotalDFA.Elab


--variable {α : Type v} [Hashable α] [instBeq : BEq α] (γ : Type w) (F : α)

variable {Q : Type u} {Sigma : Type v}

--#TotalDFA M₂ with Q₂ : q0, q1, q2; S₂ : a, b; (q0,b,q0), (q0,a,q1), (q1,a,q0), (q1,b,q1); garbage_state: q2 ; q0; q1

def M₂ := TotalDFA[Q₂: q0,q1,q2; S₂: a,b; Delta: (q0,b,q0), (q0,a,q1), (q1,a,q0), (q1,b,q1); q0: q0; F: q1]

def L : Language S₂ := fun w => w.count .a % 2 = 1
def B_star : Language S₂ := (fun w => w = [.b])*

example : [.b,.b,.a] ∈ L := by unfold L; simp only [Membership.mem]; decide

example : [.b,.b,.a] ∈ M₂.Language := by
  simp only [Membership.mem, TotalDFA.Language, TotalDFA.δ_word]
  change (M₂.δ (M₂.δ (M₂.δ M₂.q0 S₂.b) S₂.b) S₂.a) ∈ M₂.F
  decide

@[simp]
theorem List.mem_iff_Mem (l : List α) (a : α) : a ∈ l ↔ Mem a l := by rfl

theorem delta_word_concat' {Q Sigma : Type u} [Fintype Q] [Fintype Sigma] (M : TotalDFA Q Sigma) (v w : Word Sigma) (q : Q) : M.δ_word q (v*w) = M.δ_word (M.δ_word q v) w := by
  induction v generalizing q with
  | nil => rfl
  | cons a v' ih =>
    have aux : (a::v') * w = a::(v'*w) := by rfl
    rw [aux]
    conv => lhs; unfold TotalDFA.δ_word
    conv => rhs; conv => arg 2; unfold TotalDFA.δ_word
    specialize ih (M.δ q a)
    exact ih

theorem nil_nmem_language : [] ∉ M₂.Language := by
  unfold TotalDFA.Language
  simp only [Membership.mem]
  intro contra
  change (M₂.δ_word M₂.q0 []) ∈ M₂.F at contra
  simp only [TotalDFA.δ_word, M₂] at contra
  sorry

#check List.append_eq_append_iff

theorem cons_mem_kstar {Sigma : Type u} [DecidableEq Sigma] (L : Language Sigma) (v w : Word Sigma) (v_mem : v ∈ L) : w ∈ L* → v * w ∈ L* := by
  intro w_mem
  rcases w_mem with ⟨n, w_mem⟩
  exists n+1
  rw [pow_as_concat]
  . simp only [Nat.add_one_sub_one]
    exists v
    constructor
    . exact v_mem
    . exists w
  . simp only [gt_iff_lt, Nat.zero_lt_succ]

example (w v : Word S₂) : w ∈ M₂.Language -> v ∈ B_star -> v*w ∈ M₂.Language := by
  intro w_mem v_mem
  unfold TotalDFA.Language
  simp only [Membership.mem]
  change (M₂.δ_word M₂.q0 (v * w)) ∈ M₂.F
  rw [delta_word_concat']

  /- das kann man separat beweisen -/
  have delta_v : M₂.δ_word M₂.q0 v = M₂.q0 := by
    induction v with
    | nil => rfl
    | cons σ v' ih =>
      unfold TotalDFA.δ_word

      have sig_eq : σ = .b := by
        unfold B_star at v_mem
        rcases v_mem with ⟨n, v_mem⟩
        cases n with
        | zero => contradiction
        | succ n =>
          rcases v_mem with ⟨x, x_mem, y, y_mem, v_eq⟩
          simp only [Membership.mem] at x_mem
          rw [x_mem] at v_eq
          change σ :: v' = .b::y at v_eq
          grind

      /- allgemein: für alle w ∈ {b}* ist jedes teilwort wieder drin -/
      have v'_mem : v' ∈ B_star := by
        rw [sig_eq] at v_mem
        rcases v_mem with ⟨n, v_mem⟩
        unfold B_star
        cases n with
        | zero => contradiction
        | succ n =>
          exists n

          /-rw [Language.mem_pow] at *
          rcases v_mem with ⟨l, v_eq, l_len, u_mem⟩
          have := List.exists_cons_of_length_eq_add_one l_len
          rcases this with ⟨hd, l', l_eq⟩
          exists l'
          constructor
          . rw [l_eq, List.flatten_cons] at v_eq
            have aux : hd = [S₂.b] := by
              specialize u_mem hd (by grind)
              simp only [Membership.mem] at u_mem; exact u_mem
            grind
          . constructor
            . grind
            . intro u u_mem'; specialize u_mem u (by grind); exact u_mem -/
          sorry

      rw [sig_eq]
      specialize ih v'_mem
      have delta_eq : M₂.δ M₂.q0 S₂.b = M₂.q0 := rfl
      rw [delta_eq]
      exact ih

  rw [delta_v]
  exact w_mem

theorem concat_a (w : Word S₂) : w ∈ M₂.Language -> .a::w ∉ M₂.Language := by
  intro w_mem contra
  unfold TotalDFA.Language at *
  simp only [Membership.mem] at *
  change (M₂.δ_word M₂.q0 w) ∈ M₂.F at w_mem
  change (M₂.δ_word M₂.q0 (.a :: w)) ∈ M₂.F at contra
  simp only [TotalDFA.δ_word] at contra
  have delta_eq : M₂.δ M₂.q0 .a = some .q1 := by decide
  rw [delta_eq] at contra

  induction w with
  | nil => apply nil_nmem_language w_mem
  | cons σ x ih =>
    simp only [TotalDFA.δ_word] at contra w_mem
    cases σ with
    | a =>

      sorry
    | b =>
      sorry

example : ∃ (M : TotalDFA (Option Q₂) S₂), M.Language = L  := by
  exists M₂
  --unfold TotalDFA.Language L
  apply Set.ext
  intro w
  constructor
  . intro w_mem
    --simp only [Membership.mem] at *
    --change (M₂.δ_word M₂.q0 w) ∈ M₂.F at w_mem
    induction h : w.length generalizing w with
    | zero =>
      have aux := nil_nmem_language
      rw [← List.eq_nil_iff_length_eq_zero] at h
      rw [h] at w_mem
      contradiction
    | succ n ih =>
      have w_eq := List.exists_cons_of_length_eq_add_one h
      rcases w_eq with ⟨σ, v, w_eq⟩


      sorry

  . sorry

example : ∃ (M : TotalDFA (Option Q₂) S₂), M.Language = L  := by
  exists M₂
  unfold TotalDFA.Language L
  apply Set.ext
  intro w
  constructor
  . intro w_mem
    simp only [Membership.mem] at *
    change (M₂.δ_word M₂.q0 w) ∈ M₂.F at w_mem
    induction w with
    | nil =>
      sorry
    | cons σ v ih =>
      simp only [TotalDFA.δ_word] at w_mem
      suffices σ = .b by

        sorry

      sorry

  . sorry

--#TotalDFA M₁ with Q₁ : q0, q1; S₁ : a; (q0,a,q1), (q1,a,q0); garbage_state: q1 ; q0; q0
def M₁ := TotalDFA[Q₁ : q0, q1; S₁ : a; Delta: (q0,a,q1), (q1,a,q0); q0: q0; F: q0]

theorem shift_first (w : Word S₁) : .a::w = w*[.a] := by
  induction w with
  | nil => rfl
  | cons σ v ih =>
    have sig_eq : σ = .a := rfl
    rw [sig_eq, ih]
    have aux : .a::v*[.a] = (.a::v)*[.a] := rfl
    rw [aux, ih]

theorem concat_a_nmem (w : Word S₁) : w ∈ M₁.Language -> .a::w ∉ M₁.Language := by
  unfold TotalDFA.Language
  simp only [Membership.mem]
  intro w_mem
  intro contra
  change (M₁.δ_word M₁.q0 w) ∈ M₁.F at w_mem
  change (M₁.δ_word M₁.q0 (S₁.a :: w)) ∈ M₁.F at contra
  have F_eq : M₁.F = [some .q0] := rfl
  rw [F_eq] at w_mem contra
  simp only [List.mem_singleton] at *
  rw [shift_first, delta_word_concat', w_mem] at contra
  contradiction

theorem concat_a_mem (w : Word S₁) : w ∉ M₁.Language -> .a::w ∈ M₁.Language := by
  intro w_nmem
  unfold TotalDFA.Language at *
  simp [Membership.mem] at *
  change (M₁.δ_word M₁.q0 w) ∉ M₁.F at w_nmem
  change M₁.δ_word M₁.q0 (.a::w) ∈ M₁.F
  rw [shift_first]
  rw [delta_word_concat']
  have F_eq : M₁.F = [some .q0] := rfl
  have delta_eq : M₁.δ_word M₁.q0 w = some .q1 := by
    apply Classical.byContradiction
    intro contra
    cases eq : M₁.δ_word M₁.q0 w <;> sorry
  rw [delta_eq]
  decide

theorem M₁_lang_eq : M₁.Language = fun w => w.length % 2 = 0 := by
  unfold TotalDFA.Language
  apply Set.ext
  intro w
  simp only [Membership.mem]
  induction w with
  | nil =>
    unfold TotalDFA.δ_word
    simp only [List.length_nil, Nat.zero_mod, iff_true]
    change M₁.q0 ∈ [some .q0]
    decide
  | cons σ v ih =>
    sorry
    /-
        cases delta_eq : M₁.δ_word M₁.q0 v with
    | none => sorry
    | some q0 =>
      rw [← List.mem_singleton] at delta_eq
      have aux := ih.mp delta_eq
      have neq_zero : (σ :: v).length % 2 ≠ 0 := by grind
      have nmem := concat_a_nmem v delta_eq
      exact iff_of_false nmem neq_zero
    | q1 =>
      have nmem : M₁.δ_word M₁.q0 v ∉ M₁.F := by
        intro contra
        rw [delta_eq] at contra
        contradiction
      have neq_zero : v.length % 2 ≠ 0 := by
        intro contra
        exact absurd (ih.mpr contra) nmem
      constructor
      . grind
      . intro len
        apply concat_a_mem; exact nmem
    -/
