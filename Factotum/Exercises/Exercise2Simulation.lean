import Factotum.NFA.Elab
import Factotum.FAToString

variable {Sigma : Type u} {Q1 : Type u1} {Q2 : Type u2} [Fintype Q1] [Fintype Q2] [Fintype Sigma]

  structure NFASimulation (nfa1 : NFA Q1 Sigma) (nfa2 : NFA Q2 Sigma) where
    rel : Set (Q1 × Q2)
    start : ∀ q01 ∈ nfa1.Q0, ∃ q02 ∈ nfa2.Q0, (q01, q02) ∈ rel
    step : ∀ {q1 : Q1} {q2 : Q2} {a : Sigma}, (q1, q2) ∈ rel -> ∀ q1' ∈ (nfa1.δ q1 a), ∃ q2' ∈ (nfa2.δ q2 a), (q1', q2') ∈ rel
    final : ∀ {q1 : Q1} {q2 : Q2}, (q1, q2) ∈ rel -> q1 ∈ nfa1.F -> q2 ∈ nfa2.F

def M1 := NFA[Q: q0,q1,q2; S: a,b; Delta: (q0,a,q2),(q0,b,q1),(q0,b,q2),(q1,b,q0),(q1,b,q2); Q0: q0; F: q2]
def M2 := M1.to_TotalDFA.to_NFA

theorem part_b : ∃ (nfa1 : NFA (Powertype Q) S) (nfa2 : NFA Q S), nfa1.Language ⊆ nfa2.Language ∧ ¬∃ (_ : NFASimulation nfa1 nfa2), True := by
  exists M2, M1
  constructor
  . intro w w_mem
    have lang_eq1 : M1.to_TotalDFA.Language = M1.Language := NFA_totalDFA_lang_eq M1
    have lang_eq2 : M2.Language = M1.to_TotalDFA.Language := totalDFA_NFA_lang_eq M1.to_TotalDFA
    rwa [lang_eq2, lang_eq1] at w_mem -- B^)

  . rintro ⟨⟨sim, start, step, final⟩, _⟩

    let q01 := Finset.mk [Q.q0]
    have q01_mem : q01 ∈ M2.Q0 := by decide

    have sim_start : sim (q01,.q0) := by
      have aux := start q01 q01_mem
      rcases aux with ⟨q02, q02_mem, mem_sim⟩
      change q02 ∈ [.q0] at q02_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at q02_mem
      rwa [← q02_mem]

    have mem_step : sim (Finset.mk [.q1,.q2], .q2) := by
      have aux := step (a := .b) sim_start
      specialize aux (Finset.mk [.q1,.q2])
      have mem_delta : Finset.mk [.q1,.q2] ∈ M2.δ q01 .b := by decide
      have aux2 := aux mem_delta
      rcases aux2 with ⟨r, r_mem, mem_sim⟩
      have : M1.δ Q.q0 S.b = [.q1,.q2] := by decide
      simp only [this, List.mem_cons, List.not_mem_nil, or_false] at r_mem
      rcases r_mem with inl | inr
      . rw [inl] at mem_sim
        false_or_by_contra
        have mem_F : Finset.mk [.q1,.q2] ∈ M2.F := by decide
        have aux3 := final mem_sim mem_F
        contradiction
      . rwa [inr] at mem_sim

    have delta_undef : M1.δ .q2 .a = [] := by decide

    have delta_q1_q2 : Finset.mk [.q0,.q2] ∈ M2.δ (Finset.mk [.q1,.q2]) .b := by decide

    have mem_step2 := step (a := .b) mem_step (Finset.mk [.q0, .q2]) delta_q1_q2
    rcases mem_step2 with ⟨r, r_mem, mem_sim⟩
    contradiction
