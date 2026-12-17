import Lean
import Factotum.Basic
import FormaleSystemeInLean.Lecture4

syntax (name := nfa_term) "NFA[" ident ":" ident,* ";" ident ":" ident,* ";" "Delta:" transition,* ";" "Q0:" ident,* ";" "F:" ident,* "]" : term
syntax (name := nfa_term2) "NFA[" ident ":" ident,* ";" ident ";" "Delta:" transition,* ";" "Q0:" ident,* ";" "F:" ident,* "]" : term
syntax "NFA[" ident ";" ident ";" "Delta:" transition,* ";" "Q0:" ident,* ";" "F:" ident,* "]" : term

/-
macro for creating an NFA with previously defined Q and Sigma.
only works when there are already DecidableEq & Fintype instances for Q and Sigma
-/
macro_rules
| `(NFA[$q_name; $s_name; Delta: $[($a,$b,$c)],*; Q0: $[$Q0],*; F: $[$f],*]) =>
    `( NFA.mk (Q := $q_name) (Sigma := $s_name) (nondet_function_from_pairs [$[Prod.mk (Prod.mk .$a .$b) .$c],*]) [$[.$Q0],*] [$[.$f],*] )

/-
term elab for creating an NFA along with inductive types for Q and Sigma, including various typeclass instances
-/
open Lean Elab Term Command in
@[term_elab nfa_term]
def elabNFA : TermElab := fun stx _ => do
  match stx with
    | `(NFA[$q_name : $[$q],*; $s_name : $[$s],*; Delta: $[($a,$b,$c)],*; Q0: $[$Q0],*; F: $[$f],*]) => do

        let Q_cmd : Syntax.Command ← `(#listInductive $q_name : $[$q],*)
        let S_cmd : Syntax.Command ← `(#listInductive $s_name : $[$s],*)
        liftCommandElabM (elabCommand Q_cmd)
        liftCommandElabM (elabCommand S_cmd)

        elabTerm (← `(NFA.mk (Q := $q_name) (Sigma := $s_name) (nondet_function_from_pairs [$[Prod.mk (Prod.mk .$a .$b) .$c],*]) [$[.$Q0],*] [$[.$f],*])) none
    | _ => throwUnsupportedSyntax

/-
term elab for creating an NFA without previously defined type for Q, expecting a type for Sigma
-/
open Lean Elab Term Command in
@[term_elab nfa_term2]
def elabNFA2 : TermElab := fun stx _ => do
  match stx with
    | `(NFA[$q_name : $[$q],*; $s_name; Delta: $[($a,$b,$c)],*; Q0: $[$Q0],*; F: $[$f],*]) => do

        let Q_cmd : Syntax.Command ← `(#listInductive $q_name : $[$q],*)
        liftCommandElabM (elabCommand Q_cmd)

        elabTerm (← `(NFA.mk (Q := $q_name) (Sigma := $s_name) (nondet_function_from_pairs [$[Prod.mk (Prod.mk .$a .$b) .$c],*]) [$[.$Q0],*] [$[.$f],*])) none
    | _ => throwUnsupportedSyntax
