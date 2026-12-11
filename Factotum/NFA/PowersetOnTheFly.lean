import FormaleSystemeInLean.Lecture4
import Std.Data.HashMap

variable {Q : Type u} {Sigma : Type v} [Fintype Q] [Fintype Sigma]

def successor_states (δ : Q -> Sigma -> List Q) (R : List Q) : List (Sigma × List Q) :=
  Fintype.elems.map (fun a => (a, R.flatMap (δ · a)))

def determinize [BEq Q] [Hashable Q] (δ : Q -> Sigma -> List Q) : List Q -> Sigma -> List Q :=
  let rec loop : List (List Q) -> Std.HashMap (List Q) (List (Sigma × List Q))-> Std.HashMap (List Q) (List (Sigma × List Q))
  | [], m => m
  | q::qs, m =>
    /-
    idee:
    - neue zustände als argument
    - für jeden davon die nachfolger berechnen
    - die neuen zustände jeweils mit nachfolgern in hashmap einfügen (union?)
    - dann testen, ob irgendein nachfolger (List Q) der "neuen zustände" noch nicht in der neuen hashmap ist,
      bzw ob es in der hashmap ein mapping gibt, was eine permutation davon ist
    -/
    let new_mappings := Std.HashMap.ofList ((q::qs).map (fun R => (R, successor_states δ R)))
    let m' := new_mappings ∪ m

    sorry
  sorry
