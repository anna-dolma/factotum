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

def TotalDFA.Intersection [DecidableEq Q1] [DecidableEq Q2] (M1 : TotalDFA Q1 Sigma) (M2 : TotalDFA Q2 Sigma) : TotalDFA (Q1 × Q2) Sigma where
  δ := fun p1 a => (M1.δ p1.fst a, M2.δ p1.snd a)
  q0 := (M1.q0,M2.q0)
  F := Fintype.elems.filter (fun p => p.fst ∈ M1.F && p.snd ∈ M2.F)


theorem TotalDFA.delta_word_intersection [DecidableEq Q1] [DecidableEq Q2] (M1 : TotalDFA Q1 Sigma) (M2 : TotalDFA Q2 Sigma) (p1 p2 : Q1 × Q2) (w : Word Sigma) : (M1.Intersection M2).δ_word p1 w = p2 ↔ M1.δ_word p1.fst w = p2.fst ∧ M2.δ_word p1.snd w = p2.snd := by
  induction w generalizing p1 with
    | nil => unfold TotalDFA.δ_word at *; grind
    | cons a v ih =>
      unfold TotalDFA.δ_word
      specialize ih ((M1.Intersection M2).δ p1 a)
      assumption

theorem TotalDFA.intersection_final_state_iff [DecidableEq Q1] [DecidableEq Q2] (M1 : TotalDFA Q1 Sigma) (M2 : TotalDFA Q2 Sigma) (p : Q1 × Q2) : p ∈ (M1.Intersection M2).F ↔ p.fst ∈ M1.F ∧ p.snd ∈ M2.F := by
  unfold Intersection
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, and_iff_right_iff_imp, and_imp]
  intro F1_mem F2_mem
  exact Fintype.complete p

theorem TotalDFA.intersection_eq_language_inter [DecidableEq Q1] [DecidableEq Q2] (M1 : TotalDFA Q1 Sigma) (M2 : TotalDFA Q2 Sigma) : (M1.Intersection M2).Language = M1.Language ∩ M2.Language := by
  apply Set.ext
  intro w
  unfold TotalDFA.Language
  simp only [Membership.mem]
  have := delta_word_intersection M1 M2 (M1.q0,M2.q0)
  have q0_eq : (M1.Intersection M2).q0 = (M1.q0,M2.q0) := rfl
  rw [q0_eq]
  constructor
  . intro mem
    constructor
    . simp only [Membership.mem]
      have eq : (M1.δ_word M1.q0 w) = ((M1.Intersection M2).δ_word (M1.q0, M2.q0) w).fst := by grind
      rw [eq]
      have aux2 := intersection_final_state_iff M1 M2 ((M1.Intersection M2).δ_word (M1.q0, M2.q0) w)
      exact (aux2.mp mem).left
    . simp only [Membership.mem]
      have eq : (M2.δ_word M2.q0 w) = ((M1.Intersection M2).δ_word (M1.q0, M2.q0) w).snd := by grind
      rw [eq]
      have aux2 := intersection_final_state_iff M1 M2 ((M1.Intersection M2).δ_word (M1.q0, M2.q0) w)
      exact (aux2.mp mem).right
  . rintro ⟨mem_F1, mem_F2⟩
    simp only [Membership.mem] at *
    specialize this ((M1.δ_word M1.q0 w), (M2.δ_word M2.q0 w)) w
    have aux2 := (intersection_final_state_iff M1 M2 ((M1.δ_word M1.q0 w), (M2.δ_word M2.q0 w))).mpr
    have eq : ((M1.Intersection M2).δ_word (M1.q0, M2.q0) w) = (M1.δ_word M1.q0 w, M2.δ_word M2.q0 w) := by grind
    rw [eq]
    have : (M1.δ_word M1.q0 w, M2.δ_word M2.q0 w).fst ∈ M1.F ∧ (M1.δ_word M1.q0 w, M2.δ_word M2.q0 w).snd ∈ M2.F := by
      constructor
      . simp; assumption
      . simp; assumption
    exact aux2 this -- iiii've become so nuuuuuuuuumb (https://www.youtube.com/watch?v=_C70vDkYvqk)
