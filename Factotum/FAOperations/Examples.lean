import Factotum.FAOperations.Intersection
import Factotum.TotalDFA.Elab
import Factotum.LanguageLemmas
import Factotum.FAToString
import Factotum.TestWords

#listInductive Z : a,b

def L_a : Language Z := fun w => ∃ n, w = [.a]^n
def L_b : Language Z := fun w => ∃ n, w = [.b]^n

theorem intersection_epsilon : L_a ∩ L_b = fun w => w = [] := by
  apply Set.ext
  intro w
  constructor
  . rintro ⟨⟨n,w_eq1⟩,⟨m,w_eq2⟩⟩
    cases n with
    | zero => change w = [] at *; grind
    | succ n =>
      cases m with
      | zero => change w = [] at *; grind
      | succ m =>
        change w = .a::[.a]^n at w_eq1
        change w = .b::[.b]^m at w_eq2
        grind
  . simp only [Membership.mem]
    intro w_mem
    constructor <;> exists 0

def M_a := TotalDFA[Q : q0; Z; Delta: (q0,a,q0); q0: q0; F: q0]
def M_b := TotalDFA[Q; Z; Delta: (q0,b,q0); q0: q0; F: q0]

def prod := M_a.Intersection M_b

#eval prod
#eval prod.δ_word prod.q0 []
#eval prod.test_words [[.a],[.b],[.a,.b],[.b,.a]]

/- das hier als "lückenbeweis" für induktion??? -/
theorem M_a_delta_word_none_eq_none (w : Word Z) : M_a.δ_word none w = none := by
  induction w with
  | nil => rfl
  | cons σ v ih =>
    unfold TotalDFA.δ_word
    have : M_a.δ none σ = none := by
      cases σ <;> decide
    rwa [this]

/- und dann das hier mit MEHR LÜCKEN *_* -/
theorem M_b_delta_word_none_eq_none (w : Word Z) : M_b.δ_word none w = none := by
  induction w with
  | nil => rfl
  | cons σ v ih =>
    unfold TotalDFA.δ_word
    have : M_b.δ none σ = none := by
      cases σ <;> decide
    rwa [this]

theorem M_a_language_eq : M_a.Language = L_a := by
  unfold TotalDFA.Language L_a
  apply Set.ext
  intro w
  constructor
  . intro w_mem
    induction w with
    | nil => exists 0
    | cons x v ih =>
      unfold TotalDFA.δ_word at w_mem
      simp only [Membership.mem] at w_mem
      cases x with
      | a =>
        have : M_a.δ M_a.q0 .a = M_a.q0 := by decide
        simp [this] at w_mem
        have v_mem : v ∈ M_a.Language := by
          unfold TotalDFA.Language
          simp [Membership.mem]; assumption
        specialize ih v_mem
        simp only [Membership.mem] at ih
        rcases ih with ⟨n, v_eq⟩
        exists n+1
        rw [v_eq]
        rfl
      | b =>
        have : M_a.δ M_a.q0 Z.b = none := by decide
        rw [this, M_a_delta_word_none_eq_none] at w_mem
        contradiction
  . rintro ⟨n, w_eq⟩
    induction n generalizing w with
    | zero =>
      change w = [] at w_eq
      unfold TotalDFA.δ_word
      simp only [w_eq, M_a, Membership.mem]
      change some Q.q0 ∈ [some .q0]
      simp only [List.mem_singleton]
    | succ n ih =>
      change w = .a :: [.a]^n at w_eq
      specialize ih ([.a]^n) rfl
      rwa [w_eq]

theorem M_b_language_eq : M_b.Language = L_b := by
  unfold TotalDFA.Language L_b
  apply Set.ext
  intro w
  constructor
  . intro w_mem
    induction w with
    | nil => exists 0
    | cons x v ih =>
      unfold TotalDFA.δ_word at w_mem
      simp only [Membership.mem] at w_mem
      cases x with
      | b =>
        have : M_b.δ M_b.q0 .b = M_a.q0 := by decide
        simp [this] at w_mem
        have v_mem : v ∈ M_b.Language := by
          unfold TotalDFA.Language
          simp [Membership.mem]; assumption
        specialize ih v_mem
        simp only [Membership.mem] at ih
        rcases ih with ⟨n, v_eq⟩
        exists n+1
        rw [v_eq]
        rfl
      | a =>
        have : M_b.δ M_b.q0 Z.a = none := by decide
        rw [this, M_b_delta_word_none_eq_none] at w_mem
        contradiction
  . rintro ⟨n, w_eq⟩
    induction n generalizing w with
    | zero =>
      change w = [] at w_eq
      unfold TotalDFA.δ_word
      simp only [w_eq, M_b, Membership.mem]
      change some Q.q0 ∈ [some .q0]
      simp only [List.mem_singleton]
    | succ n ih =>
      change w = .b :: [.b]^n at w_eq
      specialize ih ([.b]^n) rfl
      rwa [w_eq]

theorem prod_language_eq : prod.Language = L_a ∩ L_b := by
  unfold prod
  rw [← M_a_language_eq, ← M_b_language_eq]
  apply TotalDFA.intersection_eq_language_inter
