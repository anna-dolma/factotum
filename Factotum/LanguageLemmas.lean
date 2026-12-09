import FormaleSystemeInLean.Lecture1

variable {Sigma : Type v}

def Word.pow (w : Word Sigma) : Nat -> Word Sigma
  | .zero => []
  | .succ n => w * w.pow n

instance : NatPow (Word Sigma) where
  pow L n := L.pow n

theorem concat_from_mem (w : Word Sigma) (mem : σ ∈ w) : ∃ u v, w = u * (σ::v) := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    simp only [List.mem_cons] at mem
    by_cases sig_eq : σ = a
    . exists [], w; rw [concat_epsilon, sig_eq]
    . simp_all only [false_or, forall_const]
      rcases ih with ⟨u, v, w_eq⟩
      exists (a::u), v
      rw [w_eq]
      rfl

/-
theorem first_power (L : Language Sigma) : L^1 = L := by
  apply Set.ext
  intro w
  constructor
  . intro w_mem
    rcases w_mem with ⟨v, v_mem, u, u_mem, w_eq⟩
    unfold Language.pow at u_mem
    rcases u_mem
    rw [epsilon_concat] at w_eq
    subst w_eq
    exact v_mem
  . intro w_mem
    exists w
    constructor
    . exact w_mem
    . exists []
      constructor
      . unfold Language.pow
        simp [Membership.mem]
      . symm
        apply epsilon_concat
-/

theorem Word.first_power (w : Word Sigma) : w^1 = w := by
  change w^((0).succ) = w
  change w * w^0 = w
  change w * [] = w
  rw [epsilon_concat]

theorem Word.pow_zero (w : Word Sigma) : w^0 = [] := rfl

@[simp]
theorem Language.pow_zero (L : Language Sigma) : L^0 = fun w => w = [] := rfl

theorem Word.add_exp (w : Word Sigma) (n m : Nat) : (w^n) * w^m = w^(n+m) := by
  induction n with
  | zero => simp only [Nat.zero_add]; rfl
  | succ n ih =>
    change (w * w^n) * w^m = w^(n + 1 + m)
    rw [Nat.add_comm n 1, Nat.add_assoc, Nat.add_comm]
    change (w * w^n) * w^m = w * w^(n + m)
    rw [mul_assoc, ih]

theorem Word.length_add (v w : Word Sigma) : (v*w).length = v.length + w.length := by
  change (v++w).length = v.length + w.length
  simp only [List.length_append]

theorem cons_has_last (w : Word Sigma) : w ≠ [] ↔ ∃ w' σ, w = w'*[σ] := by
  constructor
  . intro neq
    induction w with
    | nil => contradiction
    | cons a v ih =>
      cases v with
      | nil => exists [], a
      | cons b x =>
        specialize ih (by grind)
        rcases ih with ⟨w', σ, eq⟩
        rw [eq]
        exists (a::w'), σ
  . intro h
    rcases h with ⟨w', σ, eq⟩
    intro contra
    rw [contra] at eq
    cases w' <;> contradiction

theorem Set.txe {α : Type u} (Y X : Set α) : X = Y -> ∀ e, e ∈ X ↔ e ∈ Y := by
  intro eq; rw [eq]; simp only [implies_true]

theorem language_neq_iff (L1 L2 : Language Sigma) : L1 ≠ L2 ↔ ¬(∀ w, w ∈ L1 ↔ w ∈ L2) := by
  constructor
  . intro neq mem_iff
    exact absurd (Set.ext L1 L2 mem_iff) neq
  . intro hw eq
    simp only [eq, implies_true, not_true_eq_false] at hw

theorem Set.ext_iff {α : Type u} (Y X : Set α) : X = Y ↔ (∀ a, a ∈ X ↔ a ∈ Y) := by
  constructor
  . apply txe
  . apply ext

theorem Language.mem_complement_iff (L : Language Sigma) (w : Word Sigma) : w ∈ L.complement ↔ w ∉ L := by
  unfold complement sigma_star
  constructor
  . rintro ⟨mem, nmem⟩
    assumption
  . intro nmem
    constructor
    . simp only [Membership.mem]
    . assumption
