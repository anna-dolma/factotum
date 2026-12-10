import Factotum.DFA.Elab
import Factotum.TotalDFA.Elab
import Factotum.NFA.Elab
import Factotum.FAToString
import Factotum.TestWords

/-
This tutorial demonstrates how to construct finite automata using a special syntax.
-/

namespace DFATutorial

/-
M = ⟨Q,Σ,δ,q0,F⟩
where Q = {q0,q1}, Σ = {a,b}
δ(q0,b) = q0, δ(q0,a) = q1, δ(q1,b) = q1, δ(q1,a) = q0,
and F = {q0}

You can define M as follows:
-/

def M1 := DFA[Q : q0,q1; S : a,b; Delta: (q0,a,q1),(q0,b,q0),(q1,a,q0),(q1,b,q1); q0: q0; F: q0]

/-
Q and S are names for the types of the states and the alphabet of M1.

In some exercises you will be asked to construct an automaton for an existing alphabet.
You can do this by 
-/

def M2 := DFA[Q': q0,q1; S; Delta: (q0,a,q1),(q0,b,q0),(q1,a,q0),(q1,b,q1); q0: q0; F: q0]

/- If the states and the alphabet already exist you can simply use their names: -/

def M3 := DFA[Q; S; Delta: (q0,a,q1),(q0,b,q0),(q1,a,q0),(q1,b,q1); q0: q0; F: q0]

/-
Note that the construction will fail if the triples you provide for the transition function
are not a functional relation. The following example will fail: (try uncommenting it to see the error)
-/

--def M4 := DFA[Q; S; Delta: (q0,a,q1),(q0,a,q0),(q0,b,q0),(q1,a,q0),(q1,b,q1); q0: q0; F: q0]

/- In case you want to have a look at some automaton, use the #eval-command: -/
#eval M1

/-
Let's see if M1 recognizes the words ab and baa...
Words are represented as lists. Internally, the types Q and S are inductive types
and .b is short for S.b.
-/
#eval M1.δ_word .q0 [.b,.a]
#eval M1.δ_word .q0 [.b,.a,.a]
#eval M1.δ_word .q0 []

/-
Since writing down longer words as lists might be a bit tedious, there is another way
to test DFAs. You can write words as strings
-/
#eval M1.test_sep_strings ["a.b","c.c.c"] "."
#eval M1.test_sep_strings ["."] "." -- M1 accepts the empty word
#eval M1.test_sep_strings ["a.a", "b.b.b.a.b.a","b.a.b.a"] "."
#eval M1.test_sep_strings ["a_a"] "_" -- you can use any separator you want
#eval M1.test_sep_strings ["aaa"] "a" -- well, not any separator...

end DFATutorial

namespace TotalDFATutorial

/- constructing total DFAs works similarly -/
def M1 := TotalDFA[Q1 : q0,q1; S1 : a,b; Delta: (q0,a,q1),(q0,b,q0),(q1,a,q0),(q1,b,q1); q0: q0; F: q0]
def M2 := TotalDFA[Q2: q0,q1; S; Delta: (q0,a,q1),(q0,b,q0),(q1,a,q0),(q1,b,q1); q0: q0; F: q0]
def M3 := TotalDFA[Q; S; Delta: (q0,a,q1),(q0,b,q0),(q1,a,q0),(q1,b,q1); q0: q0; F: q0]

/-
M1's states are of type `Option Q`. this is because M1 is first created as a DFA and then
transformed into a total DFA.
-/
#check M1
#eval  M1 -- `none` is the "garbage state"

end TotalDFATutorial

namespace NFATutorial

def M1 := NFA[Q; S; Delta: (q0,a,q1),(q0,b,q0),(q1,a,q0),(q1,b,q1); Q0: q0; F: q0]
def M2 := TotalDFA[Q3: q0,q1; S; Delta: (q0,a,q1),(q0,b,q0),(q1,a,q0),(q1,b,q1); q0: q0; F: q0]
def M3 := TotalDFA[Q; S; Delta: (q0,a,q1),(q0,b,q0),(q1,a,q0),(q1,b,q1); q0: q0; F: q0]


end NFATutorial
