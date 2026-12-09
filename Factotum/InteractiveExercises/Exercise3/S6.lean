import Factotum.FAOperations.Intersection
import Factotum.TotalDFA.Elab
import Factotum.NFA.Elab
import Factotum.NFA.Lemmas
import Factotum.TestWords
import Factotum.FAToString

/-
note that each NFA needs a different type for its states because the states need to be disjoint.
-/

#listInductive S : a,b,c

def L : Language S := fun w =>
  (∃ u v, w = u * ([.b,.a] * v)) ∧ (∃ u v, w = (u * [.c,.c,.c]) * v) ∧ (∃ u, w = .a::u)

def L1 : Language S := fun w => ∃ u v, w = u * ([.b,.a] * v)
def L2 : Language S := fun w => ∃ u v, w = (u * [.c,.c,.c]) * v
def L3 : Language S := fun w => ∃ u, w = .a::u

theorem L_eq : L = L1 ∩ L2 ∩ L3 := by
  apply Set.ext
  intro w
  unfold L L1 L2 L3
  constructor
  . rintro ⟨mem1, mem2, mem3⟩
    exact ⟨⟨by assumption,by assumption⟩, by assumption⟩
  . rintro ⟨⟨mem1, mem2⟩, mem3⟩
    exact ⟨by assumption,by assumption, by assumption⟩

def M1 := NFA[Q1: q0,q1,q2,q3; S;
  Delta: (q0,a,q0),(q0,b,q0),(q0,c,q0),(q0,b,q1),(q1,a,q2),(q2,b,q3),(q3,a,q3),(q3,b,q3),(q3,c,q3);
  Q0: q0; F: q3]

def M2 := NFA[Q2: q0,q1,q2,q3; S;
  Delta: (q0,a,q0),(q0,b,q0),(q0,c,q0),(q0,c,q1),(q1,c,q2),(q2,c,q3),(q3,a,q3),(q3,b,q3),(q3,c,q3);
  Q0: q0; F: q3]

def M3 := NFA[Q3: q0,q1,q2,q3; S;
  Delta: (q0,b,q1),(q0,c,q1),(q1,a,q1),(q1,b,q1),(q1,c,q1);
  Q0: q0; F: q1]

instance Finset.instDecidableEq [DecidableEq α] : DecidableEq (Finset α)
  | a, b => Quotient.recOnSubsingleton₂ a b fun repr_a repr_b =>
    if eq : repr_a ≈ repr_b
    then isTrue (Quotient.sound eq)
    else isFalse (by intro contra; apply eq; apply Quotient.exact; exact contra)

instance [DecidableEq α] : DecidableEq (Powertype α) := Finset.instDecidableEq

def Finset.toList {α : Type u} [DecidableEq α] [Fintype α] (X : Finset α) : List α :=
  Fintype.elems.filter (· ∈ X)

instance Finset.instToString {α : Type u} [ToString α] [DecidableEq α] [Fintype α] : ToString (Finset α) where
  toString X := X.toList.toString

instance {α : Type u} [ToString α] [DecidableEq α] [Fintype α] : ToString (Powertype α) := Finset.instToString

def M := (M1.to_TotalDFA.Intersection M2.to_TotalDFA).Intersection M3.to_TotalDFA

--#eval M1.to_TotalDFA.δ

def mem_words := ["babccc","cccbaab","bbacbaabcbabcccaaabcc"]
def nmem_words := ["","abab","aaaacccbba","ccc","bab","ababccccbacbc","acccbab","bbbbbbb","ccccccc","aaaaaaaaa", "bbccbcbbcbbc", "cbabccbcaabc", "bccbabcbccbaaabc"]

def mem_words' : List (Word S) := [[.b,.a,.b,.c,.c,.c],[.c,.c,.c,.b,.a,.b],[.b,.b,.c,.c,.c,.c,.b,.a,.b,.a,.b,.c], [.c,.b,.c,.c,.b,.b,.a,.b,.c,.c,.c,.b,.a]]

--#eval M.test_words mem_words'
--#eval M.δ_word M.q0 [.b,.a,.b,.c,.c,.c]

theorem M1_q0_run (w : Word S) : ∃ (_ : M1.Run .q0 .q0 w), True := by
  induction w with
  | nil => exists .self Q1.q0
  | cons σ v ih =>
    rcases ih with ⟨r, _⟩
    have aux : Q1.q0 ∈ M1.δ Q1.q0 σ := by
      cases σ <;> decide
    exists .step r aux

theorem M1_q0_words (w : Word S) : .q0 ∈ M1.δ_word M1.Q0 w := by
  have := M1_q0_run w
  rcases this with ⟨r, _⟩
  apply run_imp_mem_δ M1 .q0 .q0 M1.Q0 w r
  simp only [M1, List.mem_cons, List.not_mem_nil, or_false]

theorem M1_q3_run (w : Word S) : ∃ (_ : M1.Run .q3 .q3 w), True := by
  induction w with
  | nil => exists .self Q1.q3
  | cons σ v ih =>
    rcases ih with ⟨r, _⟩
    have aux : Q1.q3 ∈ M1.δ Q1.q3 σ := by
      cases σ <;> decide
    exists .step r aux

theorem M1_q3_words (w : Word S) : .q3 ∈ M1.δ_word [.q3] w := by
  have := M1_q3_run w
  rcases this with ⟨r, _⟩
  apply run_imp_mem_δ M1 .q3 .q3 [.q3] w r
  simp only [List.mem_cons, List.not_mem_nil, or_false]

theorem M1_accepts_bab : [.b,.a,.b] ∈ M1.Language := by
  rw [acc_run_iff_δ_word_contains_final]
  exists .q3

example (u : Word S) : (u * [.b,.a,.b]) ∈ M1.Language := by
  unfold NFA.Language
  exists .q0, .q3

  sorry

theorem M1_lang_eq : M1.Language = fun w => ∃ u v, w = u * ([.b,.a] * v) := by
  apply Set.ext
  intro w
  constructor
  . intro w_mem
    rw [acc_run_iff_δ_word_contains_final] at w_mem
    rcases w_mem with ⟨qf, dw_eq, qf_mem⟩
    induction w with
    | nil =>
      simp only [M1, List.mem_cons, List.not_mem_nil, or_false, NFA.δ_word] at qf_mem dw_eq
      rw [qf_mem] at dw_eq
      contradiction
    | cons σ x ih =>
      simp only [NFA.δ_word] at dw_eq
      cases σ with
        | b =>
            change qf ∈ M1.δ_word [.q0,.q1] x at dw_eq
            /-
            case distinction:
            if x is empty, contradiction
            if x = a::y, exists [] y
            else (x = b ∨ x = c): ih should be applicable
            -/
            sorry
        | _ => sorry
  . sorry
