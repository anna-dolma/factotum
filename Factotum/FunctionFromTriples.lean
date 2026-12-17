import FormaleSystemeInLean.Set
/-!
Functions for creating a function from a list of triples.
-/

def List.isTotal {α : Type u} {β : Type v} [BEq α] [T1 : Fintype α] (l : List (α × β)) : Bool :=
  T1.elems.all fun a => (l.map (·.fst)).contains a

def List.isFunctional {α : Type u} {β : Type v} [DecidableEq α] (l : List (α × β)) : Bool := (l.map (·.fst)).Nodup

def delta_from_pairs {Q : Type u} {Sigma : Type v} [BEq Q] [BEq Sigma] (l : List ((Q × Sigma) × Q)) : Q -> Sigma -> Option Q :=
fun a q =>
  let ts := l.filter ( ·.fst == (a, q))
  match ts.head? with
  | none => none
  | some t => t.snd

def partial_function_from_pairs {α : Type u} {β : Type v} [BEq α] (l : List (α × β)) : α -> Option β :=
fun a =>
  match l.find? (·.fst == a) with
  | none => none
  | some t => t.snd

def optional_function_from_pairs {α : Type u} {β : Type v} [DecidableEq α] [Inhabited α] [Inhabited β] [Fintype α] (l : List (α × β)) : Option (α -> β) :=
  if l.isTotal && l.isFunctional then
    fun a => (l.find? (·.fst == a)).get!.snd
  else none

def nondet_function_from_pairs {Q Sigma : Type u} [BEq Q] [BEq Sigma] (l : List ((Q × Sigma) × Q)) : Q -> Sigma -> List Q :=
fun a q => (l.filter ( ·.fst == (a, q))).map (fun t => t.snd)

def to_triples {α : Type u} {β : Type v} {γ : Type w} [T1 : Fintype α] [T2 : Fintype β] (f : α -> β -> γ) : List (α × β × γ) :=
  T1.elems.flatMap fun a => T2.elems.map fun b => (a,b,f a b)
