import FormaleSystemeInLean.Lecture3

instance {α : Type u} {β : Type v} [Fintype α] [Fintype β] : Fintype (α × β) where
  elems := Fintype.elems.flatMap (fun a => Fintype.elems.map fun b => (a,b))
  complete := by
    intro p
    simp only [List.mem_flatMap, List.mem_map]
    exists p.fst
    constructor
    . exact Fintype.complete p.fst
    . exists p.snd
      constructor
      . exact Fintype.complete p.snd
      . rfl

variable {Q1 : Type u1} {Q2 : Type u2} {Sigma : Type v} [Fintype Q1] [Fintype Q2] [Fintype Sigma]

def TotalDFA.Intersection [DecidableEq Q1] [DecidableEq Q2] (M1 : TotalDFA Q1 Sigma) (M2 : TotalDFA Q2 Sigma) : DFA (Q1 × Q2) Sigma where
  δ := fun p1 a => (M1.δ p1.fst a, M2.δ p1.snd a)
  q0 := (M1.q0,M2.q0)
  F := Fintype.elems.filter (fun p => p.fst ∈ M1.F && p.snd ∈ M2.F)

theorem TotalDFA.intersection_eq_language_inter [DecidableEq Q1] [DecidableEq Q2] (M1 : TotalDFA Q1 Sigma) (M2 : TotalDFA Q2 Sigma) : (M1.Intersection M2).Language = M1.Language ∩ M2.Language := by
  apply Set.ext
  intro w
  constructor
  . intro w_mem
    constructor
    .
      sorry
    . sorry
  . sorry
