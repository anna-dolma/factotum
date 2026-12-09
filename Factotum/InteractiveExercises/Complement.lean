import Factotum.FAOperations.Complement
import Factotum.TotalDFA.Elab
import Factotum.DFA.Elab
import Factotum.FAToString
import Factotum.LanguageLemmas

/-  you can change the states and the alphabet of your DFA -/
#listInductive Q : q0,q1,q2
#listInductive S : a,b,c

def M := DFA[Q; S; Delta: (q0,a,q1),(q1,b,q2); q0: q0; F: q2]

theorem M_language_eq : M.Language = fun w => w = [.a,.b] := by
  apply Set.ext
  intro w
  constructor
  . rintro ⟨qf, dw_eq, qf_mem⟩
    change qf ∈ [.q2] at qf_mem
    simp only [List.mem_singleton] at qf_mem
    rw [qf_mem] at dw_eq
    cases w with
    | nil => contradiction
    | cons σ v =>
      cases v with
      | nil => cases σ <;> contradiction
      | cons γ x =>
        simp only [Membership.mem, List.cons.injEq]
        have sig_eq : σ = .a := by
          cases σ with
            | a => rfl
            | _ => contradiction
        constructor
        . exact sig_eq
        . rw [sig_eq] at dw_eq
          have g_eq : γ = .b := by
            cases γ with
              | b => rfl
              | _ => contradiction
          constructor
          . exact g_eq
          . rw [g_eq] at dw_eq
            cases x with
            | nil => rfl
            | cons hd tl => contradiction
  . intro w_mem
    simp [Membership.mem] at w_mem
    rw [w_mem]
    exists .q2

#eval M.Complement--.δ_word .q0 [.a,.a]

theorem DFA.complement_language_ne : ∃ (M : DFA Q S), M.Language.complement ≠ M.Complement.Language := by
  exists M
  intro eq

  have mem : [.a,.a] ∈ M.Language.complement := by
    unfold Language.complement
    constructor
    . simp only [Membership.mem, sigma_star]
    . rw [M_language_eq]
      simp only [Membership.mem, List.cons.injEq, reduceCtorEq, and_true, and_false,
        not_false_eq_true]

  have aux : M.Complement.δ_word .q0 [.a,.a] = none := by decide

  have nmem : [.a,.a] ∉ M.Complement.Language := by
    unfold DFA.Language
    rintro ⟨qf, dw_eq, qf_mem⟩
    contradiction

  rw [Set.ext_iff] at eq
  specialize eq [.a,.a]
  have := eq.mp mem
  contradiction
