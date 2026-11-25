import FormaleSystemeInLean.Lecture4
import Factotum.Basic
import Lean

/- makros um DFAs mit commands zu erzeugen -/

syntax "#DFA" ident "with"
  ident ":" ident,* ";"
  ident ":" ident,* ";"
  transition,* ";"
  ident ";"
  ident,* : command

syntax "#TotalDFA" ident "with"
  ident ":" ident,* ";"
  ident ":" ident,* ";"
  transition,* ";"
  "garbage_state:" ident ";"
  ident ";"
  ident,* : command

syntax "#TotalDFA2" ident "with"
  ident ":" ident,* ";"
  ident ":" ident,* ";"
  transition,* ";"
  ident ";"
  ident,* : command

-- tests ob neue syntax etwas kaputtmacht
variable {α : Type v} [Hashable α] [instBeq : BEq α] (γ : Type w)

macro_rules
| `(#DFA $name with $q_name : $[$q],*; $s_name : $[$s],*; $[($a,$b,$c)],*; $q0; $[$f],* ) =>
    `(#listInductive $q_name : $[$q],*
      #instFintype $q_name : $[$q],*
      #listInductive $s_name : $[$s],*
      #instFintype $s_name : $[$s],*

      def l : List (($q_name × $s_name) × $q_name) := [$[⟪($a,$b,$c)⟫],*]
      def msg := if (l.map (·.fst)).Nodup then "" else "Warning: List of triples for creating transition function does not encode a functional relation!"
      #eval msg

      def $name : DFA $q_name $s_name where
        δ := delta_from_pairs [$[⟪($a,$b,$c)⟫],*]
        q0 := .$q0
        F := [$[.$f],*]
  )

| `(#TotalDFA $name with $q_name : $[$q],*; $s_name : $[$s],*; $[($a,$b,$c)],*; garbage_state: $qt; $q0; $[$f],*) =>
  `(#listInductive $q_name : $[$q],*
    #instFintype $q_name : $[$q],*
    #listInductive $s_name : $[$s],*
    #instFintype $s_name : $[$s],*

    def l : List (($q_name × $s_name) × $q_name) := [$[⟪($a,$b,$c)⟫],*]
    def msg := if (l.map (·.fst)).Nodup then "" else "Warning: List of triples for creating transition function does not encode a functional relation!"
    #eval msg

      def $name : TotalDFA $q_name $s_name where
        δ := total_delta_from_pairs [$[⟪($a,$b,$c)⟫],*] .$qt
        q0 := .$q0
        F := [$[.$f],*]
    )

/- erzeugt DFA mit totaler übergangsfunktion, indem bei fehlenden übergängen ein neuer zustand als fkt-wert genommen wird -/
| `(#TotalDFA2 $name with $q_name : $[$q],*; $s_name : $[$s],*; $[($a,$b,$c)],*; $q0; $[$f],*) =>
    let s'' := q.toList.map (fun q => q.getId.toString)
    let qt := Lean.Syntax.mkLit `ident (s''.foldl (· ++ ·) "")
  `(#listInductive $q_name : $[$q],*
    #instFintype $q_name : $[$q],*
    #listInductive $s_name : $[$s],*
    #instFintype $s_name : $[$s],*

    def l : List (($q_name × $s_name) × $q_name) := [$[⟪($a,$b,$c)⟫],*]
    def msg := if (l.map (·.fst)).Nodup then "" else "Warning: List of triples for creating transition function does not encode a functional relation!"
    #eval msg

      def $name : TotalDFA $q_name $s_name where
        δ := total_delta_from_pairs [$[⟪($a,$b,$c)⟫],*] .$qt
        q0 := .$q0
        F := [$[.$f],*]
    )

--#DFA M₁ with Q₁ : q0, q1, q2; S₁ : x, y, z; (q0,x,q1), (q0,y,q0), (q0,z,q2), (q1,x,q2), (q0,x,q0); q0; q0,q1
--#TotalDFA M₂ with Q₂ : q0, q1, q2; S₂ : a, b; (q0,a,q0), (q0,b,q1), (q1,a,q2); garbage_state: q2 ; q0; q0,q2
/-
open Lean Elab Command Term Meta

@[command_elab test_inductive]
def test_elab : CommandElab := fun _ => do
  let c := Constructor.mk (Name.mkSimple "a") (Expr.const (Name.mkSimple "Test1" ) []) --(Expr.lit (Literal.strVal "Test1"))
  let d := InductiveType.mk (Name.mkSimple "Test1") (Expr.sort 2) [c]
  --addDecl (Declaration.inductDecl [] 0 [d] false)
  --elabDeclaration (Syntax.mkLit `term "inductive T1 where | a")
  runTermElabM fun _ => do
    addDecl (Declaration.inductDecl [] 0 [d] false)
  logInfo "ich tanze rumba mit deiner mom"

@[command_elab new_ind]
def inductive_elab : CommandElab := fun stx => do
  logInfo "hausschuhe mit fröstchen"
  elabDeclaration (transform_inductive (TSyntax.mk stx))
-/
