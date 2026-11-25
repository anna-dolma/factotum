import FormaleSystemeInLean.Lecture4
import Std.Data.HashMap

variable {Q : Type u} {Sigma : Type v} [I1 : Fintype Q] [I2 : Fintype Sigma]

def TotalDFA.neighbours [BEq Q] [BEq Sigma] (M : TotalDFA Q Sigma) (q : Q) : List Q :=
  (I2.elems.map (M.δ q · )).eraseDups

def TotalDFA.extend_path [DecidableEq Q] [BEq Sigma] (M : TotalDFA Q Sigma) : List Q -> List (List Q)
  | [] => []
  | q::qs =>
    let start := (q::qs).getLast (by grind)
    ((M.neighbours q).filter (fun n => n != q && n != start)).map (fun n => n::q::qs)

def TotalDFA.extend_path' [DecidableEq Q] [BEq Sigma] (M : TotalDFA Q Sigma) : List Q -> List (List Q)
  | [] => []
  | q::qs =>
    let start := (q::qs).getLast (by grind)
    ((M.neighbours q).filter (· ∉ qs)).map (fun n => n::q::qs)

/-
def List.power_upto (l : List α) (n : Nat) : List (List α) :=
  let rec loop : Nat → List (List α)
    | 0 => [[]]
    | n+1 => let prev := loop n; prev ++ (prev.flatMap (fun l' => l.map fun e => e:: l'))
  loop n
-/

def paths [DecidableEq Q] [BEq Sigma] (M : TotalDFA Q Sigma) (q : Q) : List (List Q) :=
  let rec loop : Nat → List (List Q)
    | 0 => [[q]]
    | n+1 => let prev := loop n; prev ++ (prev.flatMap (fun p => M.extend_path' p))
  loop I1.elems.length
