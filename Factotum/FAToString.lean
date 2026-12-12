import Factotum.Basic
import Factotum.FunctionFromTriples
import FormaleSystemeInLean.Lecture4

def List.toString_curly {α : Type u} [ToString α] (l : List α) : String :=
  match l with
  | [] => "∅"
  | l => ((l.foldl (· ++ toString · ++ ",") "{").dropEnd 1).toString ++ "}"

instance {α : Type u} {β : Type v} {γ : Type w} [ToString α] [ToString β] [ToString γ] : ToString (α × β × γ) where
  toString t := s!"({t.fst},{t.snd.fst},{t.snd.snd})"

instance (priority := high) {α : Type u} {β : Type v} [ToString α] [ToString β] : ToString (α × β × (List α)) where
  toString t := s!"({t.fst},{t.snd.fst},{t.snd.snd.toString_curly})"

instance {α : Type u} {β : Type v} {γ : Type w} [T1 : Fintype α] [T2 : Fintype β] [ToString α] [ToString β] [ToString γ] : ToString (α -> β -> γ) where
  toString f := (to_triples f).toString_curly

def TotalDFA.toString {Q : Type u} {Sigma : Type v} [ToString Q] [ToString Sigma] [Tq : Fintype Q] [Ts : Fintype Sigma] (M : TotalDFA Q Sigma) : String :=
  s!"⟨ Q = {Tq.elems.toString_curly}, Σ = {Ts.elems.toString_curly}, δ = {M.δ}, q0 = {M.q0}, F = {M.F.toString_curly} ⟩"

instance {Q : Type u} {Sigma : Type v} [ToString Q] [ToString Sigma] [Tq : Fintype Q] [Ts : Fintype Sigma] : ToString (TotalDFA Q Sigma) where
  toString M := M.toString

def DFA.toString {Q : Type u} {Sigma : Type v} [ToString Q] [ToString Sigma] [Tq : Fintype Q] [Ts : Fintype Sigma] (M : DFA Q Sigma) : String :=
  s!"⟨ Q = {Tq.elems.toString_curly}, Σ = {Ts.elems.toString_curly}, δ = {M.δ}, q0 = {M.q0}, F = {M.F.toString_curly} ⟩"

instance {Q : Type u} {Sigma : Type v} [ToString Q] [ToString Sigma] [Tq : Fintype Q] [Ts : Fintype Sigma] : ToString (DFA Q Sigma) where
  toString M := M.toString

instance {Q : Type u} {Sigma : Type v} [ToString Q] [ToString Sigma] [Tq : Fintype Q] [Ts : Fintype Sigma] : Repr (DFA Q Sigma) where
  reprPrec M _ := M.toString.toFormat

def NFA.toString {Q : Type u} {Sigma : Type v} [ToString Q] [ToString Sigma] [Tq : Fintype Q] [Ts : Fintype Sigma] (M : NFA Q Sigma) : String :=
  s!"⟨ Q = {Tq.elems.toString_curly}, Σ = {Ts.elems.toString_curly}, δ = {M.δ}, q0 = {M.Q0.toString_curly}, F = {M.F.toString_curly} ⟩"

instance {Q : Type u} {Sigma : Type v} [ToString Q] [ToString Sigma] [Tq : Fintype Q] [Ts : Fintype Sigma] : ToString (NFA Q Sigma) where
  toString M := M.toString
