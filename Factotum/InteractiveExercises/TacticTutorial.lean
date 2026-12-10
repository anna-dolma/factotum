import FormaleSystemeInLean.Set
import Factotum.DFA.Elab
import Factotum.LanguageLemmas

/-
examples & explanations for tactics needed to solve some of the exercises.
hovering your cursor over the tactic name displays the docstring!
also consult the tactic reference at https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/#tactic-ref
-/

/-
to do:
- cases
- universal quantifiers in goals
- .mp, .mpr (z.b mit have)
- rw [...] at h
- let
-/

/-
`rfl`
-/
example : 1 = 1 := by rfl

/-
for Lists l1 and l2, l1 ++ l2 concatenates the two lists.
`rfl` also works when the left hand side and the right hand side of the equation
are not syntactically equal.
-/
example : ['a','b'] = ['a'] ++ ['b'] := by rfl

/-
`rw`
-/
example (l1 l2 l3 : List α) (h : l1 = l2) : l1 ++ l3 = l2 ++ l3 := by
  rw [h]

/-
`rw` also works with equivalences ↔
`exact h` closes the goal if h is an assumption that is exactly the goal
-/
example (p q r : Bool) (hpq : p ↔ q) (hqr : q → r) : p → r := by
  rw [hpq]
  exact hqr

/- sometimes you want to rewrite in the other direction (note that in `hpq` p and q are swapped) -/
example (p q r : Bool) (hpq : q ↔ p) (hqr : q → r) : p → r := by
  rw [← hpq]
  exact hqr

/-
we can prove implications such as q → p where p and q are arbitrary propositions
by assuming that q holds and then showing that p must be true.
-/
example (p q : Prop) (hp : p) : q → p := by
  /-
  try placing your cursor before and after each step of the proof
  and look at the tactic state.
  -/
  intro hq
  /-
  after introducting hypothesis `hq`, the goal is no longer an implication
  because we assume `q`. since this example is quite artificial, we already assumed p to be true
  so we can close the goal immediately.
  -/
  exact hp

/-
`intro` and `apply`
this example is a proof that the subset relation on sets is transitive.
-/
example (X Y Z : Set α) (hxy : X ⊆ Y) (hyz : Y ⊆ Z) : X ⊆ Z := by
  intro x x_mem
  apply hyz
  apply hxy
  assumption

/- `unfold` and `simp` -/
def l := [0,1,2,3,4,5] -- l is a List of natural numbers.

example : 0 ∈ l := by
  unfold l
  simp? -- adding a question mark displays the arguments (definitions and theorems) that were used to simplify the goal / hypothesis

/- `contradiction` & `rcases` -/

/- in lean, `¬p` means the same as `p → False` -/
example (p q : Prop) (hpq : ¬p ∧ q) : ¬p := by
  /-
  to prove `¬p`, we assume p to be true and then try to show our hypotheses to be contradictory
  -/
  intro hp
  /-
  we know that our assumptions already imply that `p` and `¬p` are both true, which is impossible.
  we can destructure `hpq` using `rcases`.
  -/
  rcases hpq with ⟨hnp, hq⟩
  /- as you can see, using `rcases` on a conjunction yields two separate hypotheses. -/
  contradiction

example : 7 ∉ l := by
  unfold l
  intro mem
  contradiction

/- `exists` -/
example : ∃ x, x^2 = 49 := by
  exists 7

/- universally quantified goals -/
example : ∀ n, n + 1 > n := by
  /-
  to show that something holds for all natural numbers,
  we need to show that it works for an arbitrary number n.
  -/
  intro n
  simp only [gt_iff_lt, Nat.lt_add_one]

/- `rcases` and `constructor` -/
example (h : (p ∧ q) ∨ r) : (p ∨ r) ∧ (q ∨ r) := by
  /-
  hypothesis `h` is a disjunction of a conjunction and proposition `r`.
  using `rcases` on a disjunction produces two goals because we need to handle both cases
  (the one where `(p ∧ q)` is true and the one where `r` is true)
  -/
  rcases h with ⟨hp, hq⟩ | hr
  . /-
    since we already destructured the conjunction `(p ∧ q)` there are now two separate hypotheses.
    the goal is a conjunction. so we need to prove both sides.
    using `constructor` will split the goal again.
    -/
    constructor
    . /-
      now we can choose which side of the disjunction we want to prove.
      because we have `hp`, we should choose left.
      -/
      left
      assumption
    . /-
      this goal can be closed with the exact same tactic sequence as the previous one.
      but you could also do it like this:
      -/
      apply Or.inl
      exact hq
  . /-
    now we look at the case where `r` is true.
    -/
    constructor
    . /-
      you can probably guess what right does...
      -/
      right
      assumption
    . /-
      again, there are multiple ways to prove this.
      -/
      apply Or.inr
      exact hr

/-
the following two examples show how to work with the definition of DFA.Language (the language accepted by a DFA).
the language of DFA M with states Q and alphabet Sigma is the set of words w where
w ∈ M.Language ↔ ∃ qf, M.δ_word M.q0 w = some qf ∧ qf ∈ M.F

this means: M accepts w iff there is a final state qf ∈ F that M reaches when reading w (starting at q0).

we use the DFA M1 (refer to ConstructionTutorial.lean for details about the syntax used to construct finite automata)
-/

def M1 := DFA[Q : q0,q1; S : a,b; Delta: (q0,a,q1),(q0,b,q0),(q1,a,q0),(q1,b,q1); q0: q0; F: q0]

/-
if your goal is to prove membership in the language of a DFA, you do not have to unfold the definition.
to close an existential goal you need to provide a state using `exists`.
in this example, lean is smart enough to "see" that `M1.δ_word M1.q0 w = some .q0 ∧ .q0 ∈ M.F`.
in other cases you might have to prove that the specified state fulfills the conjunction.
-/
example : [.a,.a] ∈ M1.Language := by
  exists .q0

/-
sometimes you have a hypothesis about a word being in the language of a DFA.
this example shows how to destructure such hypotheses using `rcases`.
-/
example (w : Word S) (w_mem : w ∈ M1.Language) : M1.δ_word .q0 w = some .q0 := by
  rcases w_mem with ⟨qf, dw_eq, qf_mem⟩
  change qf ∈ [.q0] at qf_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at qf_mem
  /-
  `rwa` combines `rw` and `assumption`.
  (one could also close the goal by `rw [qf_mem]; assumption`)
  -/
  rwa [qf_mem] at dw_eq

/-
`induction`
-/
theorem even_as_eq (n : Nat) : [S.a]^(2*n) = [.a,.a]^n := by
  induction n with
  | zero => rfl -- this works because for any word w, w^0 is defined as []
  | succ n ih =>
    /-
    we want to use the induction hypothesis.
    the `change` tactic can be used to write things differently when the result is definitionally equal to the original expression.
    in this case, we know that 2*(n+1) = 2n + 2 and also [.a,.a]^(n+1) is defined to be [.a,.a] * [.a,.a]^n.
    -/
    change ([S.a,.a]) * [.a]^(2*n) = [.a,.a] * [.a,.a]^n
    rw [ih]

/-
`specialize`
-/
example (p : Nat -> Prop) (h : ∀ (n : Nat), p n) : p 42 := by
  specialize h 42
  assumption

/- you can use the two directions of `iff`-hypotheses with `.mp` and `.mpr` -/
example (h : p ↔ q) (hp : p) : q := by
  /-
  h means that p → q and q → p.
  so hp implies q.
  -/
  exact h.mp hp

/- the other direction works similarly. -/
example (h : p ↔ q) (hq : q) : p := by
  exact h.mpr hq

/-
`have` can be used to prove auxiliary results within a proof.
-/
example {p q r : Prop} (h : p ↔ q) (hrq : r → q) (hr : r) : p := by
  have hq : q := by
    exact hrq hr

  exact h.mpr hq
