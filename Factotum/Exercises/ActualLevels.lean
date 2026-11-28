import Factotum.TotalDFA.Elab
import Factotum.DFA.Elab
import Factotum.Basic
import Factotum.TotalDFA.Lemmas
import Factotum.DFA.Lemmas
import Factotum.FAToString

/- L₁ = {a^2n * ab * c^2(m+1) | n>0, m ∈ ℕ} -/

#listInductive A : a,b,c

def L1 : Language A := s{w | ∃ n m, n > 0 ∧ w = (([.a]^(2*n)) * [.b,.a]) * ([.c]^((2*m)+1))}

def W : Word A := [.a,.a,.b,.a,.c]
#check Membership.mem

/-
This level is meant to introduce two very useful tactics.
Your inventory is on the right side of the screen. It contains all tactics, definitions and theorems
currently available and some explanation for each item.
-/
example : W ∈ L1 := by
  /- Try unfolding the definitions! -/
  unfold L1 W
  /-
  Now try the simp tactic, ideally using one of the definitions
  from your inventory!
  -/
  simp only [Membership.mem]
  exists 1, 0

/- vor simp only Branch und dann das was hier kommt -/
example : W ∈ L1 := by
  /- Try unfolding the definitions! -/
  unfold L1 W
  simp
  /- That didn't really help... Try using Membership.mem! -/
  simp [Membership.mem]
  /-
  Now your goal is to prove that there is a number n fulfilling some conditions.
  Specify n using `exists` followed by the number.
  -/
  exists 1
  /- Use constructor to prove the two sides of the conjunction. -/
  constructor
  . /- This is obvious. `simp` should do the trick. -/
    simp --only [Nat.lt_add_one]
  . /- Using `exists` with the right number will close the goal and finish the level! -/
    exists 0

theorem length_ge : w ∈ L1 -> w.length ≥ 2 := by
  unfold L1
  simp [Membership.mem]
  intro n gtz m w_eq
  rw [w_eq, Word.length_add, Word.length_add]
  have aux : [A.b,A.a].length = 2 := rfl
  --rw [aux]
  omega

/-
In this level we want to prove that ε ∉ L1.
To make this easier, you can make use of the fact that the length of all Words from L1 must be greater than 2.
You can find this theorem in your theorems tab.
-/
theorem epsilon_not_mem : w ∈ L1 -> w ≠ [] := by
  intro w_mem
  /-
  das have ding vielleicht mit let definieren, damit es automatisch geintrot wird
  -/
  have w_length : w.length ≥ 2 := length_ge w_mem
  unfold L1 at w_mem
  simp only [Membership.mem, gt_iff_lt, exists_and_left] at w_mem
  intro contra
  rw [contra] at w_length
  contradiction

--theorem starts_with_a : w ∈ L


namespace FALevels

#listInductive Q : q0,q1,q2,q3,q4,q5,q6,q7

def M := DFA[Q; A; Delta: (q0,a,q1), (q1,a,q2), (q2,a,q3), (q3,a,q2), (q2,b,q4), (q4,a,q5), (q5,c,q6), (q6,c,q7), (q7,c,q6); q0: q0; F: q6]
#eval M

theorem delta_word_eq_of_mem_language (w : Word A) : w ∈ M.Language ↔ M.δ_word M.q0 w = some .q6 := by
  constructor
  . intro w_mem
    simp only [Membership.mem, DFA.Language] at w_mem
    rcases w_mem with ⟨qf, dw_eq, qf_mem⟩
    change qf ∈ [.q6] at qf_mem
    grind
  . intro dw_eq
    simp only [Membership.mem, DFA.Language]
    exists .q6
    constructor
    . assumption
    . change Q.q6 ∈ [.q6]
      simp only [List.mem_cons, List.not_mem_nil, or_false]


/-
After you (hopefully) had some fun constructing a DFA, let's move on to some proofs!
The following levels revolve around the DFA M. You can look at its definition in the definition tab
on the right side of your screen. M is a DFA recognizing the language L1.
-/

/-
M does not recognize the empty word ε. When looking at the drawing of M's transition function,
this is sort of obvious. But we will prove it anyway.
-/
theorem not_empty_of_mem_language (w : Word A) (w_mem : w ∈ M.Language) : w ≠ [] := by
  unfold DFA.Language at w_mem
  simp only [Membership.mem] at w_mem
  rcases w_mem with ⟨qf, dw_eq, qf_mem⟩
  intro w_eq
  rw [w_eq] at dw_eq
  unfold DFA.δ_word at dw_eq
  change qf ∈ [.q6] at qf_mem
  rw [List.mem_singleton] at qf_mem
  rw [qf_mem] at dw_eq
  contradiction

/- idee: δ(q0,w) = δ(q2,w) -/
theorem concat_aa (w : Word A) (w_mem : w ∈ M.Language) : .a::.a::w ∈ M.Language := by
  induction w with
  | nil =>
    /- das have-statement mit let definieren, sollte automatisch geintrot werden! -/
    have := not_empty_of_mem_language [] w_mem
    contradiction
  | cons σ v ih =>
    unfold DFA.Language at *
    simp only [Membership.mem] at *
    rcases w_mem with ⟨qf, dw_eq, qf_mem⟩
    exists qf
    constructor
    .
      sorry
    . sorry

theorem first_symbol_of_mem_language (w : Word A) (w_mem : w ∈ M.Language) : ∃ v, w = .a::v := by
  cases eq : w with
  | nil => exact absurd eq (not_empty_of_mem_language w w_mem)
  | cons σ v =>
    unfold DFA.Language at w_mem
    simp only [Membership.mem] at w_mem
    rcases w_mem with ⟨qf, dw_eq, qf_mem⟩
    rw [eq, DFA.delta_word_eq_some_iff] at dw_eq
    rcases dw_eq with ⟨p, d_eq, dv_eq⟩
    exists v
    cases σ with
    | a => rfl
    | _ => contradiction

theorem last_symbol_of_mem_language (w : Word A) (w_mem : w ∈ M.Language) : ∃ v, w = v*[.c] := by
  have := not_empty_of_mem_language w w_mem
  rw [cons_has_last] at this
  rcases this with ⟨v,σ,w_eq⟩
  cases σ with
  | a =>
    have := M.delta_word_eq_some_of_prefix_of_mem v [.a] w M.q0 .q6 ((delta_word_eq_of_mem_language w).mp w_mem) w_eq
    rcases this with ⟨r, dv_eq⟩
    unfold DFA.Language at w_mem
    simp [Membership.mem] at w_mem
    rcases w_mem with ⟨qf, dw_eq, qf_mem⟩
    rw [w_eq] at dw_eq
    have := M.delta_word_concat v [.a] M.q0 r dv_eq
    sorry
  | b => sorry
  | c => exists v

theorem reaches_q2_of_mem (w : Word A) (w_mem : w ∈ M.Language) : ∃ u v, w = u*v ∧ M.δ_word M.q0 u = some .q2 := by
  have := not_empty_of_mem_language w w_mem
  rw [List.ne_nil_iff_exists_cons] at this
  rcases this with ⟨σ, v, w_eq⟩
  have aux := (delta_word_eq_of_mem_language w).mp w_mem
  -- rw [delta_word_eq_of_mem_language] at w_mem
  have := first_symbol_of_mem_language w w_mem
  rcases this with ⟨w', w_eq'⟩
  cases v with
  | nil =>
    simp only [w_eq, DFA.δ_word, Option.bind_fun_some] at aux
    cases σ <;> contradiction
  | cons x u =>
    exists [σ,x], u
    constructor
    . assumption
    . rw [DFA.delta_word_eq_some_iff]
      exists .q1
      constructor
      . cases σ with
        | a =>
          decide
        | _ =>
          simp_all only [List.cons.injEq, reduceCtorEq, false_and]
      . rw [DFA.delta_word_eq_some_iff]
        exists .q2
        --have sig_eq : σ = .a := by grind
        have : ∀ z ≠ .a, M.δ .q1 z = none := by
              intro z neq
              cases z with
              | a => contradiction
              | _ => decide
        constructor
        . cases x with
          | a => decide
          | b =>
            specialize this .b (by grind)

            sorry
          | c => sorry
        . rfl

/- für interaktiven lückenbeweis? -/
theorem last_symbol_of_mem_language' (w : Word A) (w_mem : w ∈ M.Language) : ∃ v, w = v*[.c] := by
  cases eq : w with
  | nil =>
    false_or_by_contra
    apply not_empty_of_mem_language w
    . assumption
    . assumption
  | cons σ u =>
    unfold DFA.Language at w_mem
    simp only [Membership.mem] at w_mem
    rcases w_mem with ⟨qf, dw_eq, qf_mem⟩
    have := M.last_symbol_of_mem_prefixes M.q0 qf w (by grind) dw_eq
    rcases this with ⟨w',σ', w_eq, mem_prfx⟩
    change qf ∈ [.q6] at qf_mem
    rw [List.mem_singleton] at qf_mem
    have prfx_eq : M.state_prefixes .q6 = [.c] := by decide
    rw [qf_mem, prfx_eq, List.mem_singleton] at mem_prfx
    exists w'
    rw [← eq, w_eq, mem_prfx]

end FALevels

#listInductive Q : q0,q1

def TestDelta : Q -> A -> Option Q := (function_from_pairs [((Q.q0,A.a),.q1)]).curry

def M1 : DFA Q A := by
  constructor
  . exact TestDelta
  . exact .q0
  . exact []

def M2 : TotalDFA (Option Q) A := by
  let M := DFA[Q; A; Delta: (q0,a,q1); q0: q0; F:]
  exact M.to_totalDFA

def M3 : TotalDFA (Option Q) A := by
  exact TotalDFA[Q; A; Delta: (q0,a,q1); q0: q0; F:]

set_option trace.Meta.Tactic true

def M4 : TotalDFA (Option Q) A := by
  totalDFA Q; A; Delta: (q0,a,q1); q0: q0; F: q0 --- GÄNSEHOSEN
