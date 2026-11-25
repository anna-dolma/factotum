import Factotum.NFA.Elab
import Factotum.Regexps.RegExp

def extended_fintype {α : Type u} {β : Type v} [T : Fintype α] (b : β) := {x // x ∈ T.elems } ⊕ {x // x = b}

instance {α : Type u} {β : Type v} [T1 : Fintype α] [T2 : Fintype β] : Fintype (α ⊕ β) where
  elems := sorry
  complete := sorry

structure iNFA (Q : Type u) (Sigma : Type v) [Fintype Q] where
  δ: Q → Sigma → List Q
  Q0 : List Q
  F : List Q
  transitions : List Sigma

variable {Q : Type u} {Sigma : Type v} [I1 : Fintype Q] [I2 : Fintype Sigma]

def iNFA.incoming [DecidableEq Q] [DecidableEq Sigma] (M : iNFA Q (RegExp Sigma)) (q : Q) : List Q :=
  I1.elems.filter (fun p => M.transitions.any (fun r => q ∈ M.δ p r))

def iNFA.incoming' [DecidableEq Q] [DecidableEq Sigma] (M : iNFA Q (RegExp Sigma)) (q : Q) : List (Q × (RegExp Sigma)) :=
  --I1.elems.filter (fun p => M.transitions.any (fun r => q ∈ M.δ p r))
  -- I1.elems.map (fun p => M.transitions.map (fun r => if q ∈ M.δ p r then ))
  let test := I1.elems.flatMap (fun p => M.transitions.filterMap (fun r => if q ∈ M.δ p r then some (p, r) else none))
  sorry

def testNFA := NFA[Q': q0, q1, q2, q3; Sigma': a, b, c; Delta: (q0,b,q1),(q0,a,q2),(q0,c,q3),(q1,a,q3),(q2,b,q3); Q0: q0; F: q3 ]

def iNFA.outgoing [DecidableEq Q] [DecidableEq Sigma] (M : iNFA Q (RegExp Sigma)) (q : Q) : List Q :=
  I1.elems.filter (fun p => M.transitions.any (fun r => p ∈ M.δ q r))

def NFA.unique_start_and_terminal {Q' : Type w} [DecidableEq Q] [BEq Q'] [I3 : Fintype Q'] (M : NFA Q Sigma) (qf : Q') (q0 : Q') : iNFA (Q ⊕ Q') (RegExp Sigma) where
  δ := fun q => if h : q.isLeft
    then fun R => match R with
    | .sym a =>
      if q.getLeft h ∈ M.F then (M.δ (q.getLeft h) a).map (Sum.inl · )
      else (M.δ (q.getLeft h) a).map (Sum.inl · )
    | .eps => if q.getLeft h ∈ M.F then [Sum.inr qf] else [q]
    | _ => []
    else if q.getRight (by grind) == q0 then fun R => match R with
    | .eps => M.Q0.map (Sum.inl · )
    | _ => []
    else fun _ => []
  Q0 := [Sum.inr q0]
  F  := [Sum.inr qf]
  transitions := RegExp.eps::(I2.elems.map (RegExp.sym · ))



--def test := testNFA.unique_start_and_terminal

def iNFA.remove_state [DecidableEq Q] [DecidableEq Sigma] (M : iNFA Q (RegExp Sigma)) (qᵣ : Q) : iNFA Q (RegExp Sigma) where
  δ := fun q => if q ∈ M.incoming qᵣ then fun R => sorry
    /- übergänge zu qᵣ müssen abgewandelt werden, die anderen übernehmen!!! -/
  else fun R => M.δ q R
  Q0 := M.Q0
  F := M.F
  transitions := sorry -- aus denen von M alle rausnehmen, die zu q gehören
