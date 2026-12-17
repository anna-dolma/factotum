import Factotum.FunctionFromTriples
import Lean

def Set.from_list (l : List α) : Set α := fun a => a ∈ l

/- Set Notation -/
syntax "s{" term,* "}" : term
syntax "s{" ident "|" term "}" : term

macro_rules
| `(s{$[$e],*}) => `(Set.from_list [$[$e],*])
| `(s{$x | $p}) => `(fun $x => $p)

class FromString (α : Type u) where
  fromString : String -> Option α

declare_syntax_cat transition
syntax "(" ident","ident","ident ")" : transition
syntax "⟪" transition "⟫" : term

syntax "#listInductive"  ident ":" ident,* : command
syntax "#instFintype"    ident ":" ident,* : command
syntax "#instToString"   ident ":" ident,* : command
syntax "#instFromString" ident ":" ident,* : command

/- "Das sieht aus wie Zaubersprüche" - Kristin 2026 -/

macro_rules
| `(⟪($q,$a,$p)⟫) => `(Prod.mk (Prod.mk .$q .$a) .$p)

| `(#listInductive $name : $[$c],*) =>
    `(inductive $name $[| $c:ident]* deriving DecidableEq, Inhabited, Repr
      #instFintype $name : $[$c],*
      #instToString $name : $[$c],*
      #instFromString $name : $[$c],*)

| `(#instFintype $name : $[$c],*) =>
    `(instance : Fintype $name where
          elems := [$[.$c],*]
          complete := by
            intro z; cases z <;> decide)

| `(#instToString $name : $[$cs],*) =>
    let (l,r) := (cs.zip (cs.map fun c => Lean.Syntax.mkStrLit c.getId.toString)).unzip
    `(instance : ToString $name where
      toString := (optional_function_from_pairs [$[(.$l,$r)],*]).get (by decide))

| `(#instFromString $name : $[$cs],*) =>
    let (l,r) := ((cs.map fun c => Lean.Syntax.mkStrLit c.getId.toString).zip cs).unzip
    `(instance : FromString $name where
        fromString := partial_function_from_pairs [$[($l,.$r)],*])


syntax (name := toString_cmd) "#instToString2"   ident : command
syntax (name := fintype_cmd)  "#instFintype2"    ident : command

open Lean Elab Term Command in
@[command_elab toString_cmd]
def elabFintype : CommandElab := fun stx =>
  match stx with
    | `(#instFintype2 $name) => do
      let env ← getEnv
      if let some (.inductInfo ind) := env.find? name.getId then

        let cs := ind.ctors.toArray.map (mkIdent · )

        let cmd ← `(instance : Fintype $name where
              elems := [$[.$cs],*]
              complete := by
                intro z; cases z <;> decide)

        elabCommand cmd
      else
        throwError s!"inductive type {name} not found in environment!"
    | _ => throwUnsupportedSyntax

open Lean Elab Term Command in
@[command_elab toString_cmd]
def elabToString: CommandElab := fun stx =>
  match stx with
    | `(#instToString2 $name) => do
      let env ← getEnv
      if let some (.inductInfo ind) := env.find? name.getId then

        let ctors := ind.ctors.toArray
        let ctor_names := ctors.map (fun c => mkIdent (Name.mkSimple (c.toString.takeEndWhile (· != '.')).toString))
        let (l,r) := (ctor_names.zip (ctors.map fun c => Lean.Syntax.mkStrLit c.toString)).unzip

        let cmd ← `(instance : ToString $name where
          toString := (optional_function_from_pairs [$[(.$l,$r)],*]).get (by decide))

        elabCommand cmd
      else
        throwError s!"inductive type {name} not found in environment!"
    | _ => throwUnsupportedSyntax

instance {α : Type u} [ToString α] : ToString (Option α) where
  toString O := match O with
    | none => "none"
    | some a => ToString.toString a

instance {α : Type u} [Repr α] : Repr (Option α) where
  reprPrec O _ := match O with
    | none => "none"
    | some a => repr a

/-
#listInductive Schrumms : c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30
#check instToStringSchrumms
#check instFintypeSchrumms
-/
