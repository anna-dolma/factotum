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

theorem TotalDFA.union_language_eq (M1 : TotalDFA Q1 Sigma) (M2 : TotalDFA Q2 Sigma) : (M1.Union M2).Language = M1.to_NFA.Language ∪ M2.to_NFA.Language := by
  apply Set.ext
  intro w
  constructor
  . sorry
  . sorry
