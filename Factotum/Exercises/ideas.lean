import FormaleSystemeInLean.Lecture4

-- tODO: beispiel warum die sprache davon nicht das komplement der sprache des dfa ist!!
def DFA.Complement {Q : Type u} {Sigma : Type v} [Fintype Q] [Fintype Sigma] [DecidableEq Q] (M : DFA Q Sigma) : DFA Q Sigma where
δ := M.δ
q0 := M.q0
F := Fintype.elems.filter (fun q => decide (q ∉ M.F))

def TotalDFA.Complement {Q : Type u} {Sigma : Type v} [Fintype Q] [Fintype Sigma] [DecidableEq Q] (M : TotalDFA Q Sigma) : TotalDFA Q Sigma where
δ := M.δ
q0 := M.q0
F := Fintype.elems.filter (fun q => decide (q ∉ M.F))

variable {Q : Type u} {Sigma : Type v} [Fintype Q] [Fintype Sigma]

theorem delta_word_eq_compl [DecidableEq Q] (M : DFA Q Sigma) (w : Word Sigma) (q : Q) : M.δ_word q w = M.Complement.δ_word q w  := by
  induction w generalizing q with
  | nil => simp only [DFA.δ_word]
  | cons a v ih =>
    have aux : M.δ q a = M.Complement.δ q a := by rfl
    cases d_eq : M.δ q a
    . unfold DFA.δ_word; grind
    . unfold DFA.δ_word
      rw [← aux]; grind

theorem total_delta_word_eq_compl [DecidableEq Q] (M : TotalDFA Q Sigma) (w : Word Sigma) (q : Q) : M.δ_word q w = M.Complement.δ_word q w  := by
  induction w generalizing q with
  | nil => simp only [TotalDFA.δ_word]
  | cons a v ih =>
    have aux : M.δ q a = M.Complement.δ q a := by rfl
    simp only [TotalDFA.δ_word, aux]
    exact ih (M.δ q a)

theorem compl_eq_lang_compl [DecidableEq Q] (M : TotalDFA Q Sigma) : M.Complement.Language = M.Language.complement := by
  apply Set.ext
  intro w
  have delta_eq : M.δ_word M.q0 w = M.Complement.δ_word M.Complement.q0 w := total_delta_word_eq_compl M w M.q0
  constructor
  . intro w_mem
    constructor
    . constructor
    . intro contra
      simp only [TotalDFA.Language, Membership.mem] at *
      rw [← delta_eq] at w_mem
      simp only [TotalDFA.Complement, decide_not] at w_mem
      change (M.δ_word M.q0 w) ∈ (List.filter (fun q => !decide (q ∈ M.F)) Fintype.elems) at w_mem
      simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at w_mem
      rcases w_mem with ⟨_, nmem⟩
      change (M.δ_word M.q0 w) ∈ M.F at contra
      contradiction
  . intro w_mem
    rcases w_mem with ⟨w_mem_st, w_nmem⟩
    unfold TotalDFA.Language at *
    simp only [Membership.mem] at *
    rw [← delta_eq]
    simp only [TotalDFA.Complement, decide_not]
    change (M.δ_word M.q0 w) ∈ (List.filter (fun q => !decide (q ∈ M.F)) Fintype.elems)
    simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    constructor
    . exact Fintype.complete (M.δ_word M.q0 w)
    . change (M.δ_word M.q0 w) ∉ M.F at w_nmem
      exact w_nmem
