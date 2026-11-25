import Factotum.NFA.Elab

variable {Sigma : Type u} {Q1 : Type u1} {Q2 : Type u2} [Fintype Q1] [Fintype Q2] [Fintype Sigma]

  structure NFASimulation (nfa1 : NFA Q1 Sigma) (nfa2 : NFA Q2 Sigma) where
    rel : Set (Q1 × Q2)
    start : ∀ q01 ∈ nfa1.Q0, ∃ q02 ∈ nfa2.Q0, (q01, q02) ∈ rel
    step : ∀ {q1 : Q1} {q2 : Q2} {a : Sigma}, (q1, q2) ∈ rel -> ∀ q1' ∈ (nfa1.δ q1 a), ∃ q2' ∈ (nfa2.δ q2 a), (q1', q2') ∈ rel
    final : ∀ {q1 : Q1} {q2 : Q2}, (q1, q2) ∈ rel -> q1 ∈ nfa1.F -> q2 ∈ nfa2.F


/-
def 𝓜 : NFA Q ⅀ where
      δ := fun q σ =>
        match q.val with
          | "q0" => match σ.val with
            | 'a' => [⟨"q2", by simp only [statesList]; grind⟩]
            | 'b' => [⟨"q1", by simp only [statesList]; grind⟩, ⟨"q2", by simp only [statesList]; grind⟩]
            | _ => []
          | "q1" => match σ.val with
            | 'b' => [⟨"q0", by simp only [statesList]; grind⟩, ⟨"q2", by simp only [statesList]; grind⟩]
            | _ => []
          | _ => []
      Q0 := [⟨"q0", by simp only [statesList]; grind⟩]
      F := [⟨"q2", by simp only [statesList]; grind⟩]
-/

def M1 := NFA[Q: q0,q1,q2; S: a,b; Delta: (q0,a,q2),(q0,b,q1),(q0,b,q2),(q1,b,q0),(q1,b,q2); Q0: q0; F: q2]

--theorem part_b : ∃ (nfa1 : NFA (Powertype Q) ⅀) (nfa2 : NFA Q ⅀), nfa1.Language ⊆ nfa2.Language ∧ ¬∃ (_ : NFASimulation nfa1 nfa2), True := by
