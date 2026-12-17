import Lean
import Factotum.Basic
import Factotum.FAOptionConstructors

syntax (name := tdfa_term) "TotalDFA[" ident ":" ident,* ";" ident ":" ident,* ";" "Delta:" transition,* ";" "q0:" ident ";" "F:" ident,* "]" : term
syntax (name := tdfa_term2) "TotalDFA[" ident ":" ident,* ";" ident ";" "Delta:" transition,* ";" "q0:" ident ";" "F:" ident,* "]" : term
syntax "TotalDFA[" ident ";" ident ";" "Delta:" transition,* ";" "q0:" ident ";" "F:" ident,* "]" : term
syntax "totalDFA" ident ";" ident ";" "Delta:" transition,* ";" "q0:" ident ";" "F:" ident,* : tactic

/-
macro for creating a TotalDFA with previously defined Q and Sigma.
only works when there are already DecidableEq & Fintype instances for Q and Sigma
-/
macro_rules
| `(TotalDFA[$q_name; $s_name; Delta: $[($a,$b,$c)],*; q0: $q0; F: $[$f],*]) =>
    `( ((DFA.try_mk (Q := $q_name) (Sigma := $s_name) [$[Prod.mk (Prod.mk .$a .$b) .$c],*] .$q0 [$[.$f],*]).get (by decide)).to_totalDFA)

/-
term elab for creating a TotalDFA without previously defined states and alphabet
(Q and Sigma are defined as inductive types)
-/
open Lean Elab Term Command in
@[term_elab tdfa_term]
def elabTotalDFA : TermElab := fun stx _ => do
  match stx with
    | `(TotalDFA[$q_name : $[$q],*; $s_name : $[$s],*; Delta: $[($a,$b,$c)],*; q0: $q0; F: $[$f],*]) => do

        let Q_cmd : Syntax.Command ← `(#listInductive $q_name : $[$q],*)
        let S_cmd : Syntax.Command ← `(#listInductive $s_name : $[$s],*)
        liftCommandElabM (elabCommand Q_cmd)
        liftCommandElabM (elabCommand S_cmd)

        elabTerm (← `(((DFA.try_mk (Q := $q_name) (Sigma := $s_name) [$[Prod.mk (Prod.mk .$a .$b) .$c],*] .$q0 [$[.$f],*]).get (by decide)).to_totalDFA)) none
    | _ => throwUnsupportedSyntax

/-
term elab for creating a total DFA without previously defined type for Q, expecting a type for Sigma
-/
open Lean Elab Term Command in
@[term_elab tdfa_term2]
def elabTotalDFA2 : TermElab := fun stx _ => do
  match stx with
    | `(TotalDFA[$q_name : $[$q],*; $s_name ; Delta: $[($a,$b,$c)],*; q0: $q0; F: $[$f],*]) => do

        let Q_cmd : Syntax.Command ← `(#listInductive $q_name : $[$q],*)
        liftCommandElabM (elabCommand Q_cmd)

        elabTerm (← `(((DFA.try_mk (Q := $q_name) (Sigma := $s_name) [$[Prod.mk (Prod.mk .$a .$b) .$c],*] .$q0 [$[.$f],*]).get (by decide)).to_totalDFA)) none
    | _ => throwUnsupportedSyntax

macro_rules
| `(tactic| totalDFA $q_name; $s_name; Delta: $[($a,$b,$c)],*; q0: $q0; F: $[$f],*) =>
    `(tactic| exact ((DFA.try_mk (Q := $q_name) (Sigma := $s_name) [$[Prod.mk (Prod.mk .$a .$b) .$c],*] .$q0 [$[.$f],*]).get (by decide)).to_totalDFA)
