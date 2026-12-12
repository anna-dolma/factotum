import FormaleSystemeInLean.Lecture4
import Factotum.NFA.Lemmas

instance [Fintype α] [Fintype β] : Fintype (α ⊕ β) where
  elems := Fintype.elems.map (Sum.inl ·) ++ Fintype.elems.map (Sum.inr ·)
  complete := by
    intro s
    simp only [List.mem_append, List.mem_map]
    cases h : s.isLeft
    . right
      exists s.getRight (by grind)
      constructor
      . exact Fintype.complete (s.getRight (by grind))
      . simp only [Sum.inr_getRight]
    . left
      exists s.getLeft (by grind)
      constructor
      . exact Fintype.complete (s.getLeft (by grind))
      . simp only [Sum.inl_getLeft]

variable {Q1 : Type u1} {Q2 : Type u2} {Sigma : Type v} [Fintype Q1] [Fintype Q2] [Fintype Sigma]

def TotalDFA.Union (M1 : TotalDFA Q1 Sigma) (M2 : TotalDFA Q2 Sigma) : NFA (Q1 ⊕ Q2) Sigma where
  δ := fun q a =>
    if eq : q.isLeft then [Sum.inl (M1.δ (q.getLeft eq) a)] else [Sum.inr (M2.δ (q.getRight (by grind)) a)]
  Q0 := [Sum.inl M1.q0, Sum.inr M2.q0]
  F := M1.F.map (Sum.inl · ) ++ M2.F.map (Sum.inr · )

theorem TotalDFA.union_delta_word_eq_left (M1 : TotalDFA Q1 Sigma) (M2 : TotalDFA Q2 Sigma) (q1 q2 : Q1 ⊕ Q2) (w : Word Sigma) (hl : q1.isLeft) : q2 ∈ (M1.Union M2).δ_word [q1] w ↔ q2.isLeft ∧ M1.δ_word (q1.getLeft (by grind)) w = q2.getLeft? := by
  induction w generalizing q1 with
  | nil => unfold δ_word NFA.δ_word; grind
  | cons a v ih =>
    unfold δ_word NFA.δ_word
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have : (M1.Union M2).δ q1 a = [Sum.inl (M1.δ (q1.getLeft hl) a)] := by unfold Union; grind
    rw [this]
    specialize ih (Sum.inl (M1.δ (q1.getLeft hl) a)) rfl
    assumption

theorem TotalDFA.union_delta_word_eq_right (M1 : TotalDFA Q1 Sigma) (M2 : TotalDFA Q2 Sigma) (q1 q2 : Q1 ⊕ Q2) (w : Word Sigma) (hr : q1.isRight) : q2 ∈ (M1.Union M2).δ_word [q1] w ↔ q2.isRight ∧ M2.δ_word (q1.getRight (by grind)) w = q2.getRight? := by
  induction w generalizing q1 with
  | nil => unfold δ_word NFA.δ_word; grind
  | cons a v ih =>
    unfold δ_word NFA.δ_word
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have : (M1.Union M2).δ q1 a = [Sum.inr (M2.δ (q1.getRight hr) a)] := by unfold Union; grind
    rw [this]
    specialize ih (Sum.inr (M2.δ (q1.getRight hr) a)) rfl
    assumption

theorem TotalDFA.run_start_isLeft_of_result (M1 : TotalDFA Q1 Sigma) (M2 : TotalDFA Q2 Sigma) (q1 q2 : Q1 ⊕ Q2) (w : Word Sigma) (r : (M1.Union M2).Run q1 q2 w) (hl : q2.isLeft) : q1.isLeft := by
  induction r with
  | self q => assumption
  | @step q1 q2 q3 a v r q2_mem ih =>
    specialize ih hl
    simp only [Union] at q2_mem
    grind

theorem TotalDFA.run_start_isRight_of_result (M1 : TotalDFA Q1 Sigma) (M2 : TotalDFA Q2 Sigma) (q1 q2 : Q1 ⊕ Q2) (w : Word Sigma) (r : (M1.Union M2).Run q1 q2 w) (hr : q2.isRight) : q1.isRight := by
  induction r with
  | self q => assumption
  | @step q1 q2 q3 a v r q2_mem ih =>
    specialize ih hr
    simp only [Union] at q2_mem
    grind

theorem TotalDFA.delta_right_eq_of_union_run (M1 : TotalDFA Q1 Sigma) (M2 : TotalDFA Q2 Sigma) (q1 q2 : Q1 ⊕ Q2) (w : Word Sigma) (r : (M1.Union M2).Run q1 q2 w) (hr : q1.isRight) : q2.isRight ∧ M2.δ_word (q1.getRight (by grind)) w = q2.getRight? := by
  rw [← union_delta_word_eq_right M1 M2]
  . apply run_imp_mem_δ (M1.Union M2) q1 q2 [q1] w r (by rw [List.mem_singleton])
  . assumption

theorem TotalDFA.delta_left_eq_of_union_run (M1 : TotalDFA Q1 Sigma) (M2 : TotalDFA Q2 Sigma) (q1 q2 : Q1 ⊕ Q2) (w : Word Sigma) (r : (M1.Union M2).Run q1 q2 w) (hr : q1.isLeft) : q2.isLeft ∧ M1.δ_word (q1.getLeft (by grind)) w = q2.getLeft? := by
  rw [← union_delta_word_eq_left M1 M2]
  . apply run_imp_mem_δ (M1.Union M2) q1 q2 [q1] w r (by rw [List.mem_singleton])
  . assumption

theorem TotalDFA.union_language_eq (M1 : TotalDFA Q1 Sigma) (M2 : TotalDFA Q2 Sigma) : (M1.Union M2).Language = M1.to_NFA.Language ∪ M2.to_NFA.Language := by
  apply Set.ext
  rw [totalDFA_NFA_lang_eq, totalDFA_NFA_lang_eq]
  intro w
  constructor
  . unfold NFA.Language
    intro w_mem
    rcases w_mem with ⟨q0, qf, r, fs, ac⟩
    unfold NFA.Run.from_start at fs
    unfold NFA.Run.accepts at ac
    cases hqf : qf.isLeft
    . have q0_r : q0.isRight := run_start_isRight_of_result M1 M2 q0 qf w r (by grind)
      right

      have q0_eq : q0.getRight (by grind) = M2.q0 := by
        change q0 ∈ [Sum.inl M1.q0, Sum.inr M2.q0] at fs; grind
      have qf_mem : qf.getRight (by grind) ∈ M2.F := by
        change qf ∈ M1.F.map (Sum.inl · ) ++ M2.F.map (Sum.inr · ) at ac; grind
      have := delta_right_eq_of_union_run M1 M2 q0 qf w r q0_r

      unfold TotalDFA.Language
      rcases this with ⟨l,r⟩
      simp [q0_eq] at r
      have aux : (M2.δ_word M2.q0 w) = qf.getRight (by grind) := by grind
      simp only [Membership.mem]
      rw [aux]
      assumption
    . have q0_l : q0.isLeft := run_start_isLeft_of_result M1 M2 q0 qf w r hqf
      left

      have q0_eq : q0.getLeft (by grind) = M1.q0 := by
        change q0 ∈ [Sum.inl M1.q0, Sum.inr M2.q0] at fs; grind
      have qf_mem : qf.getLeft (by grind) ∈ M1.F := by
        change qf ∈ M1.F.map (Sum.inl · ) ++ M2.F.map (Sum.inr · ) at ac; grind
      have := delta_left_eq_of_union_run M1 M2 q0 qf w r q0_l

      unfold TotalDFA.Language
      rcases this with ⟨l,r⟩
      simp [q0_eq] at r
      have aux : (M1.δ_word M1.q0 w) = qf.getLeft (by grind) := by grind
      simp only [Membership.mem]
      rw [aux]
      assumption
  . rintro (w_mem_l | w_mem_r)
    . change M1.δ_word M1.q0 w ∈ M1.F at w_mem_l
      rw [acc_run_iff_δ_word_contains_final]
      exists Sum.inl (M1.δ_word M1.q0 w)
      constructor
      . have := union_delta_word_eq_left M1 M2 (Sum.inl M1.q0) (Sum.inl (M1.δ_word M1.q0 w)) w (by grind)
        suffices h : Sum.inl (M1.δ_word M1.q0 w) ∈ (M1.Union M2).δ_word [Sum.inl M1.q0] w by
          have sub : [Sum.inl M1.q0] ⊆ (M1.Union M2).Q0 := by
            simp only [Union, List.cons_subset, List.mem_cons, reduceCtorEq, List.not_mem_nil,
              or_self, or_false, List.Subset.refl, List.subset_cons_of_subset, and_self]
          exact NFA.delta_word_subset (M1.Union M2) w (M1.Union M2).Q0 [Sum.inl M1.q0] sub (Sum.inl (M1.δ_word M1.q0 w)) h
        grind
      . simp only [Union, List.mem_append, List.mem_map, Sum.inl.injEq, exists_eq_right,
        reduceCtorEq, and_false, exists_false, or_false]
        assumption
    . change M2.δ_word M2.q0 w ∈ M2.F at w_mem_r
      rw [acc_run_iff_δ_word_contains_final]
      exists Sum.inr (M2.δ_word M2.q0 w)
      constructor
      . have := union_delta_word_eq_right M1 M2 (Sum.inr M2.q0) (Sum.inr (M2.δ_word M2.q0 w)) w (by grind)
        suffices h : Sum.inr (M2.δ_word M2.q0 w) ∈ (M1.Union M2).δ_word [Sum.inr M2.q0] w by
          have sub : [Sum.inr M2.q0] ⊆ (M1.Union M2).Q0 := by
            simp only [Union, List.Subset.refl, List.subset_cons_of_subset]
          exact NFA.delta_word_subset (M1.Union M2) w (M1.Union M2).Q0 [Sum.inr M2.q0] sub (Sum.inr (M2.δ_word M2.q0 w)) h
        grind
      . simp only [Union, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false,
        Sum.inr.injEq, exists_eq_right, false_or]
        assumption
