import FormaleSystemeInLean.Lecture1
import Factotum.Basic

inductive RegExp (Sigma : Type u) where
| eps      : RegExp Sigma
| sym      : Sigma -> RegExp Sigma
| alt      : RegExp Sigma -> RegExp Sigma -> RegExp Sigma
| concat   : RegExp Sigma -> RegExp Sigma -> RegExp Sigma
| kstar    : RegExp Sigma -> RegExp Sigma
deriving DecidableEq

declare_syntax_cat regexp
syntax regexp "|" regexp      : regexp
syntax regexp "∘" regexp      : regexp
syntax regexp "*"             : regexp
syntax ident                  : regexp
syntax str                    : regexp
syntax "ε"                    : regexp
syntax "(" regexp ")"         : regexp
syntax "R[" regexp "]"        : term

macro_rules
| `(R[ $r1 | $r2 ]) => `(RegExp.alt R[$r1] R[$r2])
| `(R[ $r1 ∘ $r2 ]) => `(RegExp.concat R[$r1] R[$r2])
| `(R[ $r1* ])      => `(RegExp.kstar R[$r1])
| `(R[ ε ])         => `(RegExp.eps)
| `(R[ $a:ident ])  => `(RegExp.sym $a)
| `(R[ $a:str ])    => `(RegExp.sym $a)
| `(R[ ($r) ])      => `(R[$r])

def RegExp.Language {Sigma : Type u} : RegExp Sigma -> Language Sigma
| .eps          => fun w => w = []
| .sym a        => fun w => w = [a]
| .kstar r      => r.Language*
| .alt r1 r2    => r1.Language ∪ r2.Language
| .concat r1 r2 => r1.Language * r2.Language

def RegExp.toString {Sigma : Type u} [ToString Sigma] : RegExp Sigma -> String
| .eps => "ε"
| .sym a => ToString.toString a
| .alt r s => s!"{r.toString} | {s.toString}"
| .concat r s => s!"{r.toString}{s.toString}"
| .kstar r => s!"{r.toString}*"

instance {Sigma : Type u} [ToString Sigma] : ToString (RegExp Sigma) where
toString r := r.toString
