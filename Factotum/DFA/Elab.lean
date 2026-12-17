import Lean
import Factotum.Basic
import Factotum.FAOptionConstructors

syntax (name := dfa_term) "DFA[" ident ":" ident,* ";" ident ":" ident,* ";" "Delta:" transition,* ";" "q0:" ident ";" "F:" ident,* "]" : term
syntax (name := dfa_term2) "DFA[" ident ":" ident,* ";" ident ";" "Delta:" transition,* ";" "q0:" ident ";" "F:" ident,* "]" : term
syntax "DFA[" ident ";" ident ";" "Delta:" transition,* ";" "q0:" ident ";" "F:" ident,* "]" : term

syntax "DFA " ident ";" ident ";" "Delta:" transition,* ";" "q0:" ident ";" "F:" ident,* : term


/-
macro for creating a DFA with previously defined Q and Sigma.
only works when there are already DecidableEq & Fintype instances for Q and Sigma
-/
macro_rules
| `(DFA[$q_name; $s_name; Delta: $[($a,$b,$c)],*; q0: $q0; F: $[$f],*]) =>
    `((DFA.try_mk (Q := $q_name) (Sigma := $s_name) [$[Prod.mk (Prod.mk .$a .$b) .$c],*] .$q0 [$[.$f],*]).get (by decide))

| `(DFA $q_name; $s_name; Delta: $[($a,$b,$c)],*; q0: $q0; F: $[$f],* ) =>
    `((DFA.try_mk (Q := $q_name) (Sigma := $s_name) [$[Prod.mk (Prod.mk .$a .$b) .$c],*] .$q0 [$[.$f],*]).get (by decide))

/-
#listInductive X : a,b
#listInductive Y : p,q

def Mx := DFA Y; X; Delta: (q,a,p),(p,b,q); q0: q; F: p
-/

/-
term elab for creating a DFA without previously defined types for Q and Sigma
(Q and Sigma are defined as inductive types)
-/
open Lean Elab Term Command in
@[term_elab dfa_term]
def elabDfa : TermElab := fun stx _ => do
  match stx with
    | `(DFA[$q_name : $[$q],*; $s_name : $[$s],*; Delta: $[($a,$b,$c)],*; q0: $q0; F: $[$f],*]) => do

        let Q_cmd : Syntax.Command ← `(#listInductive $q_name : $[$q],*)
        let S_cmd : Syntax.Command ← `(#listInductive $s_name : $[$s],*)
        liftCommandElabM (elabCommand Q_cmd)
        liftCommandElabM (elabCommand S_cmd)

        elabTerm (← `((DFA.try_mk (Q := $q_name) (Sigma := $s_name) [$[Prod.mk (Prod.mk .$a .$b) .$c],*] .$q0 [$[.$f],*]).get (by decide))) none
    | _ => throwUnsupportedSyntax

/-
term elab for creating a DFA without previously defined type for Q, expecting a type for Sigma
-/
open Lean Elab Term Command in
@[term_elab dfa_term2]
def elabDfa2 : TermElab := fun stx _ => do
  match stx with
    | `(DFA[$q_name : $[$q],*; $s_name; Delta: $[($a,$b,$c)],*; q0: $q0; F: $[$f],*]) => do

        let Q_cmd : Syntax.Command ← `(#listInductive $q_name : $[$q],*)
        liftCommandElabM (elabCommand Q_cmd)

        elabTerm (← `((DFA.try_mk (Q := $q_name) (Sigma := $s_name) [$[Prod.mk (Prod.mk .$a .$b) .$c],*] .$q0 [$[.$f],*]).get (by decide))) none
    | _ => throwUnsupportedSyntax
