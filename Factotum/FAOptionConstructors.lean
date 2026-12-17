import Factotum.FunctionFromTriples
import FormaleSystemeInLean.Lecture4

def DFA.try_mk {Q : Type u} {Sigma : Type v} [Fintype Q] [Fintype Sigma] [DecidableEq Q] [DecidableEq Sigma] (triples : List ((Q × Sigma) × Q)) (q0 : Q) (F : List Q) : Option (DFA Q Sigma) :=
  if triples.isFunctional then
    some (DFA.mk (partial_function_from_pairs triples).curry q0 F)
  else none

def TotalDFA.try_mk {Q : Type u} {Sigma : Type v} [Fintype Q] [Fintype Sigma] [DecidableEq Q] [DecidableEq Sigma] (triples : List ((Q × Sigma) × Q)) (q0 : Q) (F : List Q) : Option (TotalDFA (Option Q) Sigma) :=
  if triples.isFunctional then
    some (DFA.mk (partial_function_from_pairs triples).curry q0 F).to_totalDFA
  else none
