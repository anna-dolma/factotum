import FormaleSystemeInLean.Lecture4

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

theorem TotalDFA.union_language_eq (M1 : TotalDFA Q1 Sigma) (M2 : TotalDFA Q2 Sigma) : (M1.Union M2).Language = M1.to_NFA.Language ∪ M2.to_NFA.Language := by
  apply Set.ext
  intro w
  constructor
  . rw [acc_run_iff_δ_word_contains_final]
    rintro ⟨qf, ⟨mem_dw, mem_F⟩⟩
    cases w with
    | nil =>
      unfold NFA.δ_word at mem_dw
      simp only [Union, List.mem_cons, List.not_mem_nil, or_false, List.mem_append, List.mem_map] at mem_dw mem_F
      rcases mem_dw with inl | inr
      . left
        rw [acc_run_iff_δ_word_contains_final]

        sorry
      . sorry
    | cons a v =>
      sorry
  . sorry
