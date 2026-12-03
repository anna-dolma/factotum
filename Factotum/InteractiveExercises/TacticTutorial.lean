import FormaleSystemeInLean.Set

/-
examples & explanations for tactics needed to solve some of the exercises.
hovering your cursor over the tactic name displays the docstring!
also consult the tactic reference at https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/#tactic-ref
-/

/-
to do:
- rcases with exists
- cases
- have
- change
- induction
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
