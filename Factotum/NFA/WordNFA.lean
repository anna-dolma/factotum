import FormaleSystemeInLean.Lecture4

variable {Q : Type u} {Sigma : Type v} [T1 : Fintype Q] [T2 : Fintype Sigma]

/- geht so nicht, weil es unendlich viele wörter gibt -/
--abbrev WordNFA := NFA Q (Word Sigma)

structure WordNFA (Q : Type u) (Sigma : Type v) [Fintype Q] [Fintype Sigma] where
  δ: Q → Word Sigma → List Q
  Q0 : List Q
  F : List Q

structure εNFA (Q : Type u) (Sigma : Type v) [Fintype Q] [Fintype Sigma] where
  δ: Q → Sigma ⊕ Unit → List Q
  Q0 : List Q
  F : List Q

partial def εNFA.δ_word (nfa : εNFA Q Sigma) (R : List Q) : Word Sigma → List Q
  | .nil => R
  | .cons a v => nfa.δ_word (R.flatMap (nfa.δ · (Sum.inl a))) v ++ nfa.δ_word (R.flatMap (nfa.δ · (Sum.inr ()))) (a::v)

/-
def εNFA.ε_closure (nfa : εNFA Q Sigma) [BEq Q] (q : Q) : List Q :=
  let rec loop : List Q -> List Q
    | [] => loop (nfa.δ q (Sum.inr ()))
    | hd::tl => let reachable := (hd::tl ).flatMap (nfa.δ · (Sum.inr ()))
                if reachable == hd::tl then hd::tl else loop reachable
  loop []
-/


instance {α : Type u} {β : Type v} [A : Fintype α] [B : Fintype β] : Fintype (α ⊕ β) where
  elems := A.elems.map (Sum.inl · ) ++ B.elems.map (Sum.inr · )
  complete := by
    intro s
    cases s with
    | inl a =>
      simp only [List.mem_append, List.mem_map, Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
      exact A.complete a
    | inr b =>
      simp only [List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, Sum.inr.injEq, exists_eq_right, false_or]
      exact B.complete b

def WordNFA.elim_word_transitions (Q' : Type w) [Fintype Q'] (M : WordNFA Q Sigma) : WordNFA (Q ⊕ Q') Sigma where
  δ := sorry
  Q0 := M.Q0.map (Sum.inl · )
  F := M.F.map (Sum.inl · )
