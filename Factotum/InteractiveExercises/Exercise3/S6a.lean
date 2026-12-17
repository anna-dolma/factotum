import Factotum.FAOperations.Union
import Factotum.FAToString
import Factotum.TestWords
import Factotum.TotalDFA.Elab
import Factotum.NFA.Elab

def Finset.toList {α : Type u} [DecidableEq α] [Fintype α] (X : Finset α) : List α :=
  Fintype.elems.filter (· ∈ X)

instance Finset.instToString {α : Type u} [ToString α] [DecidableEq α] [Fintype α] : ToString (Finset α) where
  toString X := X.toList.toString

instance {α : Type u} [ToString α] [DecidableEq α] [Fintype α] : ToString (Powertype α) := Finset.instToString


#listInductive S : a,b,c

def L : Language S := fun w => (w.count .a % 2 = 1 ∧ w.count .b % 2 = 0) ∨ ∃ u v, w = (u * [.c,.c,.c]) * v

def M1 := NFA[Q1 : q0,q1,q2,q3; S;
  Delta: (q0,a,q1),(q0,b,q2),(q1,a,q0),(q1,b,q3),(q2,a,q3),(q2,b,q0),(q3,a,q2),(q3,b,q1);
  Q0: q0; F: q1]

def M2 := NFA[Q2 : q4,q5,q6,q7; S;
  Delta: (q4,a,q4),(q4,b,q4),(q4,c,q4),(q4,c,q5),(q5,c,q6),(q6,c,q7),(q7,a,q7),(q7,b,q7),(q7,c,q7);
  Q0: q4; F: q7]

def M := M1.to_TotalDFA.Union M2.to_TotalDFA

def M3 := M2.to_TotalDFA
#eval M3.δ_word M3.q0 [.c,.c,.c]
#eval M -- solid...
#eval M.δ_word M.Q0 [.c,.c,.c]

theorem mem_L_iff (w : Word S) : w ∈ L ↔ (w.count .a % 2 = 1 && w.count .b % 2 = 0) || [.c,.c,.c].IsInfix w := by
  unfold L
  simp only [Membership.mem, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  . rintro (⟨count_a, count_b⟩ | ⟨u, v, w_eq⟩)
    . left; exact And.intro count_a count_b
    . right
      unfold List.IsInfix
      exists u,v
      rw [w_eq]
      rfl
  . rintro (⟨count_a, count_b⟩ | ⟨u, v, w_eq⟩)
    . left; exact And.intro count_a count_b
    . right
      exists u,v
      rw [← w_eq]
      rfl

instance (w : Word S) : Decidable (w ∈ L) := by
  rw [mem_L_iff]
  cases w.count .a % 2 = 1 && w.count .b % 2 = 0
  . simp only [Bool.false_or, decide_eq_true_eq]
    exact List.decidableInfix [S.c,.c,.c] w
  . simp only [Bool.true_or]
    exact instDecidableTrue
