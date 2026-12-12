import Factotum.FAOperations.Intersection
import Factotum.TotalDFA.Elab
import Factotum.LanguageLemmas
import Factotum.FAToString
import Factotum.TestWords

/- this command creates an inductive type representing the alphabet {a,b}. -/
#listInductive Z : a,b

/-
now, we define two languages using this alphabet:
L_a = {a}* and L_b = {b}*.
before you continue reading, ask yourself: what is L_a ∩ L_b?
-/
def L_a : Language Z := fun w => ∃ n, w = [.a]^n
def L_b : Language Z := fun w => ∃ n, w = [.b]^n

/- to prove that a word is in one of those languages you can simply specify the right exponent. -/
example : [.a,.a,.a] ∈ L_a := by exists 3

/-
let's prove that the intersection of L_a and L_b is {ε}!
-/
theorem intersection_epsilon : L_a ∩ L_b = fun w => w = [] := by
  /-
  we want to prove that two sets are equal, which can be achieved by showing
  that they have exactly the same elements.
  -/
  apply Set.ext
  intro w
  /-
  by applying `constructor`, we split the goal.
  now we have to prove that
  1.) if w ∈ L_a ∩ L_b, then w ∈ {ε}, and
  2.) if w ∈ {ε}, then w ∈ L_a ∩ L_b.
  -/
  constructor
  . rintro ⟨⟨n,w_eq1⟩,⟨m,w_eq2⟩⟩
    /-
    look at the tactic state! we assume that w is in both languages.
    that means, w is a power of a and also a power of b.
    this can only be true if the exponents n and m are both zero.
    we do a case distinction on n and m.
    -/
    cases n with
    | zero =>
      simp only [Membership.mem]
      /- hint: you can use a specific lemma or the definition of Word.pow. -/
      sorry
    | succ n =>
      /-
      in the next cases, n or m is greater than zero.
      -/
      cases m with
      | zero =>
        change w = Z.a::[Z.a]^n at w_eq1
        simp only [Membership.mem]
        sorry
      | succ m =>
        change w = .a::[.a]^n at w_eq1
        change w = .b::[.b]^m at w_eq2
        simp only [Membership.mem]
        /-
        hint:
        use one of the hypotheses. a word cannot be empty and nonempty at the same time!
        -/
        sorry
  . simp only [Membership.mem]
    intro w_mem
    constructor
    /-
    can you prove that w is contained in both languages?
    (look at the example above this proof to find out how to prove membership)
    -/
    . sorry
    . sorry

def M_a := TotalDFA[Q : q0; Z; Delta: (q0,a,q0); q0: q0; F: q0]
def M_b := TotalDFA[Q; Z; Delta: (q0,b,q0); q0: q0; F: q0]

def prod := M_a.Intersection M_b

#eval prod -- prints the string representation of the total DFA prod
#eval prod.δ_word prod.q0 []
#eval prod.test_words [[.a],[.b],[.a,.b],[.b,.a]]

/-
(explain briefly why there is a state called none)

if you print M_a using `#eval`, you will notice that the state `none` has only
transitions to itself. in the lecture this is called "Fangzustand".
for any σ, M_a.δ none σ = none. therefore, if M_a ends up in the state `none` while
reading a word, it will stay there.

-/
theorem M_a_delta_word_none_eq_none (w : Word Z) : M_a.δ_word none w = none := by
  induction w with
  | nil =>
    /- hint: look at the definition of `DFA.δ_word`! -/
    sorry
  | cons σ v ih =>
    /- start by unfolding the definition of `DFA.δ_word` -/

    have aux : M_a.δ none σ = none := by
      cases σ <;> decide

    /- now use `aux` and `ih` to finish the proof! -/
    sorry

/-
what we just proved about M_a also holds for M_b.
the proof should be very similar. can you do finish it by yourself this time? (:
-/
theorem M_b_delta_word_none_eq_none (w : Word Z) : M_b.δ_word none w = none := by
  sorry

/- let's prove that M_a recognizes the language {a}*! -/
theorem M_a_language_eq : M_a.Language = L_a := by
  unfold L_a
  apply Set.ext
  intro w
  /- to show that two sets are equal, we need to prove inclusion in two directions. -/
  constructor
  . /- if w is in the language of M_a, then there must be a natural number n such that w = a^n. -/
    intro w_mem
    /- we will prove this by induction on w -/
    induction w with
    | nil =>
      /- which exponent produces the empty word? (: -/
      sorry
    | cons σ v ih =>
      /-
      now we have induction hypothesis `ih` and we also know that σ*v ∈ M_a.Language.
      -/
      unfold TotalDFA.Language TotalDFA.δ_word at w_mem
      simp only [Membership.mem] at w_mem
      /-
      we do a case distinction on σ.
      -/
      cases σ with
      | a =>
        /-
        if σ = a, then δ(q0,σ) = q0. but then δ(q0,σ*v) = δ(δ(q0,σ),v) = δ(q0,v).
        this implies v ∈ M_a.Language and enables us to use `ih`.
        -/
        have da_eq : M_a.δ M_a.q0 .a = M_a.q0 := by decide
        simp only [da_eq] at w_mem
        have v_mem : v ∈ M_a.Language := by assumption
        specialize ih v_mem
        rcases ih with ⟨n, v_eq⟩
        /-
        if v = a^n, then what is the right exponent for a*v? can you find it and finish the proof?
        -/
        sorry
      | b =>
        /- if σ = b, then σ * v cannot be accepted by M_a. -/
        have aux : M_a.δ M_a.q0 Z.b = none := by decide
        /-
        use `aux` and `M_a_delta_word_none_eq_none`.
        then you should be able to close the goal by `contradiction`.
        -/
        sorry
  . /- if w = a^n for some natural number n, then M_a accepts w. -/
    /- `rintro` combines `rcases` and `intro` -/
    rintro ⟨n, w_eq⟩
    induction n generalizing w with
    | zero =>
      rw [Word.pow_zero] at w_eq
      rw [w_eq]
      unfold TotalDFA.Language
      /- since the only final state of M_a is `some .q0`, we can change the goal...-/
      change M_a.δ_word M_a.q0 [] ∈ [some .q0]
      rw [List.mem_singleton]
      sorry
    | succ n ih =>
      specialize ih ([.a]^n) rfl
      rwa [w_eq]

/-
after filling the `sorry`s in `M_a_language_eq`, can you prove that M_b accepts the language {b}*?
M_b is almost the same DFA as M_a (only the transitions with a and b are switched) so the proof will be almost the same.
-/
theorem M_b_language_eq : M_b.Language = L_b := by sorry

/-
now we can prove that the language accepted by the intersection of M_a and M_b is equal to the language containing only [].
-/
theorem prod_language_eq : prod.Language = fun w => w = [] := by
  unfold prod
  /-
  hints:
  - use `intersection_epsilon` (proven earlier in this file)
  - the language accepted by the intersection of two total DFAs is equal to the intersection of their languages
  - `TotalDFA.intersection_eq_language_inter` is the corresponding theorem
    (in `TheoremOverview.lean` there is an example how to use it)
  -/
  sorry
