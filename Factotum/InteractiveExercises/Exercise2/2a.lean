import Factotum.DFA.Elab
import Factotum.DFA.Lemmas
import Factotum.TotalDFA.Elab
import Factotum.FAToString
import Factotum.TestWords

/-
L₁ = {a^2n * ab * c^2(m+1) | n>0, m ∈ ℕ}

Task:
1) construct a DFA recognizing L₁
2) uncomment the #eval-statements below to test whether your DFA recognizes some selected words from L₁
   and rejects words not contained in L₁ (optional: try some other examples! (^:)
3) complete the proofs

If you are unsure how to construct a DFA, read the tutorial (Tutorial.lean)!
Before attempting to fill the `sorry`s in the proofs, you should read the tactics tutorial (unless you already know lean).
-/

/-
the #listInductive command defines inductive types Q and A which you should use for
the alphabet and states of your DFA. if you need more than seven states, just add them after q7.
you can name the states with any identifier you like.
-/
#listInductive A : a,b,c
#listInductive Q : q0,q1,q2,q3,q4,q5,q6,q7

/- replace `sorry` with your DFA! (: -/
def M1 : DFA Q A := sorry
/-
def M1 : DFA Q A := DFA[Q; A;
  Delta: (q0,a,q1), (q1,a,q2), (q2,a,q3), (q3,a,q2),
  (q2,b,q4), (q4,a,q5), (q5,c,q6), (q6,c,q7), (q7,c,q6);
  q0: q0; F: q6]
-/

def L1_words : List String := ["a.a.b.a.c", "a.a.a.a.b.a.c.c.c", "a.a.a.a.a.a.a.a.b.a.c.c.c",
  "a.a.b.a.c.c.c.c.c.c.c.c.c.c.c.c.c", "a.a.a.a.a.a.b.a.c.c.c", "a.a.a.a.b.a.c.c.c.c.c.c.c.c.c.c.c.c.c.c.c", "a.a.a.a.a.a.a.a.a.a.b.a.c.c.c.c.c.c.c.c.c.c.c.c.c.c.c"]
def not_L1_words : List String := ["a.b.a.c", "a.c.a.b", "a", "b", "c", "", "a.a.a", "a.a.a.a.b.a.c.c",
  "a.a.a.b.a.c.c.c.c.c", "a.a.a.a.b.a.c.c.c.a", "a.a.a.a.b.a.c.c.c.b"]

/- uncomment these statements to test your DFA! -/
--#eval M1.test_strings L1_words "."     -- should be `true`!
--#eval M1.test_strings not_L1_words "." -- should be `false`!

/-
to do:
theorems:
- the only suffix allowed for words from M1.Language is cc (anything other than c gets rejected)
  - for every state q of M1, if q has a transition to an accepting state then this transition has to be with c?
-/

/-
M does not recognize the empty word ε. When looking at a drawing of M's transition function,
this is sort of obvious. But we will prove it anyway.
The first steps of the proof are already done. Now your task is to prove that the hypotheses are contradictory
(which is why the goal is "False").
-/
theorem not_empty_of_mem_language (w : Word A) (w_mem : w ∈ M1.Language) : w ≠ [] := by
  unfold DFA.Language at w_mem
  simp only [Membership.mem] at w_mem
  rcases w_mem with ⟨qf, dw_eq, qf_mem⟩
  change qf ∈ M1.F at qf_mem
  intro w_eq
  /-
  Hints:
  - look at the definition of DFA.δ_word
  - you should use the assumption that w is the empty word
  -/
  sorry

/-
The DFA M1 is meant to recognize L1. Every word in the language of M1 should start with a.
-/
theorem first_symbol_of_mem_language (w : Word A) (w_mem : w ∈ M1.Language) : ∃ v, w = .a::v := by
  /-
  We do a case distiction on w. Since we already proved that ε ∉ L(M1),
  the first case yields a contradiction.
  -/
  cases eq : w with
  | nil =>
    have := not_empty_of_mem_language w w_mem
    /-
    Look at your assumptions...
    -/
    sorry
  | cons σ v =>
    unfold DFA.Language at w_mem
    simp only [Membership.mem] at w_mem
    rcases w_mem with ⟨qf, dw_eq, qf_mem⟩
    rw [eq, DFA.delta_word_eq_some_iff] at dw_eq
    rcases dw_eq with ⟨p, d_eq, dv_eq⟩
    exists v
    /-
    All you need to prove now is that σ = a. We do a case distinction on σ.
    If σ ≠ a you should be able to find a contradiction.
    -/
    cases σ with
    | a => sorry
    | _ => sorry

/-
Every word in L1 ends with c. If M1 recognizes c, then every word in the language of M1 should also end with c.
TO DO: this might depend too much on the student's solution
-/
theorem last_symbol_of_mem_language' (w : Word A) (w_mem : w ∈ M1.Language) : ∃ v, w = v*[.c] := by
  cases eq : w with
  | nil =>
    /- Remember the previous theorem? -/
    sorry
  | cons σ u =>
    rcases w_mem with ⟨qf, dw_eq, qf_mem⟩
    change qf ∈ M1.F at qf_mem
    have has_last := (cons_has_last w).mp (by grind)
    rcases has_last with ⟨w', σ, w_eq⟩
    exists w'
    rw [← eq, w_eq]
    /-
    now we know that w has a last symbol σ. we need to prove that σ is c.
    -/
    suffices σ = .c by grind
    /-
    we do a case distinction on σ. for a and b you should find a contradiction.
    -/
    cases eq : σ with
    | c =>
      sorry
    | a =>
      have := DFA.delta_word_eq_some_of_prefix M1 w' [σ] w M1.q0 qf dw_eq w_eq
      rw [w_eq] at dw_eq
      rcases this with ⟨r, dw'_eq⟩
      have aux := M1.delta_word_concat w' [σ] M1.q0 r dw'_eq
      simp [aux, DFA.δ_word] at dw_eq
      /-
      your DFA M1 should not have a transition with a to any final state.
      -/
      sorry
    | b =>
      /- this should be almost the same as the case for σ = a. -/
      sorry

/-
this DFA does not recognize L₁ - but almost.
-/
def M2 : DFA Q A := DFA[Q; A;
  Delta: (q0,a,q1), (q1,a,q2), (q2,a,q3), (q3,a,q0),
  (q2,b,q4), (q4,a,q5), (q5,c,q6), (q6,c,q7), (q7,c,q6);
  q0: q0; F: q6]

def L1 : Language A := s{w | ∃ n m, n > 0 ∧ w = (([.a]^(2*n)) * [.b,.a]) * ([.c]^((2*m)+1))}

/-
fill in the gaps to prove that M2 does not recognize L1!
-/
example : M2.Language ≠ L1 := by
  rw [language_neq_iff]
  intro eq

  /-
  we assume that the language of M2 is equal to L1 to prove the theorem by contradiction.
  to show that two sets are not equal, it suffices to find an element that is in one of the sets
  but not in the other one.
  -/
  let example_word : Word A := sorry

  have mem_L1 : example_word ∈ L1 := by sorry

  have nmem_M2_lang : example_word ∉ M2.Language := by
    /-
    hints:
    - if M2 does not accept your `example_word`, then `M2.δ_word M2.q0 example_word` should not be a final state of M2.
    - M2 has only one final state
    - you can look at hint #1 in the `further_hints` section
    -/
    unfold DFA.Language
    rintro ⟨qf, dw_eq, qf_mem⟩
    sorry

  have mem_M2_lang := (eq example_word).mpr mem_L1

  /- can you do the last step? (: -/
  sorry

/-
only read this if you are stuck!
-/
section further_hints

/-
for M2.Language ≠ L1:
hint #1:
- you should choose an example_word such that M2.δ_word M2.q0 example_word ∉ M2.F
- that means, either M2.δ_word M2.q0 example_word = none (and none ∉ M2.F) or
  there is a state q, q ∉ M2.F and M2.δ_word M2.q0 example_word = some q
- you can prove this with `have : M2.δ_word M2.q0 example_word = q := by decide`
-/

end further_hints

section solutions

/-
example : M2.Language ≠ L1 := by
  rw [language_neq_iff]
  intro eq

  have mem : [.a,.a,.a,.a,.b,.a,.c] ∈ L1 := by exists 2,0

  have nmem : [.a,.a,.a,.a,.b,.b,.c] ∉ M2.Language := by
    have : M2.δ_word M2.q0 [.a,.a,.a,.a,.b,.b,.c] = none := by decide
    unfold DFA.Language
    rintro ⟨qf, dw_eq, qf_mem⟩
    contradiction

  specialize eq [.a,.a,.a,.a,.b,.a,.c]

  exact absurd (eq.mpr mem) nmem
-/

end solutions
