import Factotum.TotalDFA.Elab

def l1 : List (Option String) := []
#eval l1.all (·.isSome)

def String.to_word (α : Type u) [FromString α] (s : String) (sep : String) : Option (List α) :=
  if s = sep then some [] else
  let opt_as := (s.splitOn sep).map (fun s => FromString.fromString (α := α) s)
  if h : opt_as.all (·.isSome) then
    opt_as.attach.map (·.val.get (by grind))
  else none

def String.word_from_chars (α : Type u) [FromString α] (s : String) : Option (List α) :=
  let rec loop : List Char -> List α -> Option (List α)
  | [], l => some l
  | c::cs, l => match FromString.fromString (α := α) c.toString with
    | none => none
    | some a => loop cs (l ++ [a])
  loop s.chars.toList []

def String.word_from_chars' {α : Type u} [inst : FromString α] (s : String) : Option (List α) :=
  let rec loop : List Char -> List α -> Option (List α)
  | [], l => some l
  | c::cs, l => match inst.fromString (α := α) c.toString with
    | none => none
    | some a => loop cs (l ++ [a])
  loop s.chars.toList []

section

variable {Q : Type u} {Sigma : Type v} [Fintype Q] [Fintype Sigma]

def TotalDFA.test_words [DecidableEq Q] (M : TotalDFA Q Sigma) (l : List (Word Sigma)) : Bool :=
  l.all (fun w => decide (M.δ_word M.q0 w ∈ M.F))

/- if any words contains something that cannot be mapped to an element of Sigma, the test fails. -/
def TotalDFA.test_sep_strings [DecidableEq Q] [FromString Sigma] (M : TotalDFA Q Sigma) (l : List String) (sep : String) : Bool :=
  let words := l.map fun w => (w.to_word Sigma sep)
  if h : words.all (·.isSome) then
    M.test_words (words.attach.map (·.val.get (by grind)))
  else false

def TotalDFA.test_strings [DecidableEq Q] [FromString Sigma] (M : TotalDFA Q Sigma) (l : List String) : Bool :=
  let words := l.map (fun s => if s == "" then some [] else s.word_from_chars Sigma)
  if h : words.all (·.isSome) then
    M.test_words (words.attach.map (·.val.get (by grind)))
  else false

def DFA.test_words [DecidableEq Q] (M : DFA Q Sigma) (l : List (Word Sigma)) : Bool :=
  l.all (fun w => decide (
    if eq_some : (M.δ_word M.q0 w).isSome then (M.δ_word M.q0 w).get (by grind) ∈ M.F
    else false))

def DFA.test_sep_strings [DecidableEq Q] [FromString Sigma] (M : DFA Q Sigma) (l : List String) (sep : String) : Bool :=
  let words := l.map fun w => (w.to_word Sigma sep)
  if h : words.all (·.isSome) then
    M.test_words (words.attach.map (·.val.get (by grind)))
  else false

def DFA.test_strings [DecidableEq Q] [FromString Sigma] (M : DFA Q Sigma) (l : List String) : Bool :=
  let words := l.map (fun s => if s == "" then some [] else s.word_from_chars Sigma)
  if h : words.all (·.isSome) then
    M.test_words (words.attach.map (·.val.get (by grind)))
  else false

def NFA.test_words [DecidableEq Q] (M : NFA Q Sigma) (l : List (Word Sigma)) : Bool :=
  l.all (fun w => decide ((M.δ_word M.Q0 w).any (· ∈ M.F)))

def NFA.test_sep_strings [DecidableEq Q] [FromString Sigma] (M : NFA Q Sigma) (l : List String) (sep : String) : Bool :=
  let words := l.map fun w => (w.to_word Sigma sep)
  if h : words.all (·.isSome) then
    M.test_words (words.attach.map (·.val.get (by grind)))
  else false

def NFA.test_strings [DecidableEq Q] [FromString Sigma] (M : NFA Q Sigma) (l : List String) : Bool :=
  let words := l.map (fun s => if s == "" then some [] else s.word_from_chars Sigma)
  if h : words.all (·.isSome) then
    M.test_words (words.attach.map (·.val.get (by grind)))
  else false

def TotalDFA.state_sequence (M : TotalDFA Q Sigma) (w : Word Sigma) : List Q :=
  let rec loop : Word Sigma -> Q -> List Q -> List Q
  | [], q, qs => q::qs
  | σ::v, q, qs => loop v (M.δ q σ) (q::qs)
  (loop w M.q0 []).reverse

def word_from_mapping (m : Sigma -> Char) (w : String) : Word Sigma :=
  w.toList.filterMap (fun c => Fintype.elems.find? (m · = c))

end
