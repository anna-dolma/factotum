import Factotum.DFA.Elab
import Factotum.TotalDFA.Elab
import Factotum.NFA.Elab
import Factotum.FAToString
import Factotum.TestWords

#listInductive Q : q0,q1,q2
#listInductive A : a,b,c

namespace DFAExamples

/- create DFA with existing Q and Sigma (requires DecidableEq and Fintype instances) -/
def dfa1 := DFA[Q; A; Delta: (q0,a,q0), (q0,b,q1), (q1,a,q1), (q1,c,q2); q0: q0; F: q2]

/- create DFA without previously defined Q and Sigma (term elab declares inductive types and creates necessary typeclass instances) -/
def dfa2 := DFA[Q': q0,q1,q2; Sigma': a,b,c; Delta: (q0,a,q0), (q0,b,q1), (q1,a,q1), (q1,c,q2); q0: q0; F: q2]

/- create DFA with existing type A for Sigma and new type Q'' for Q -/
def dfa3 := DFA[Q'': q0,q1,q2; A; Delta: (q0,a,q0), (q0,b,q1), (q1,a,q1), (q1,c,q2); q0: q0; F: q2]

#eval dfa3
#eval dfa2
#eval dfa1

#eval dfa1.δ_word .q0 [.b,.c]

def mem_words := ["aabac","bc","baaaac"]
def sep_mem_words := ["a.b.a.c", "b.c"]
def nmem_words := ["aaba","bc","baaaac",""]
def faulty_words := ["aabad","bc","baaaac"]

#eval dfa1.test_strings mem_words
#eval dfa1.test_strings nmem_words
#eval dfa1.test_strings faulty_words
#eval dfa1.test_sep_strings sep_mem_words "."

end DFAExamples

namespace TotalDFAExamples

def dfa1 := TotalDFA[Q; A; Delta: (q0,a,q0), (q0,b,q1), (q1,a,q1), (q1,c,q2); q0: q0; F: q2]

def dfa2 := TotalDFA[Q1: q0,q1,q2; Sigma'': a,b,c; Delta: (q0,a,q0), (q0,b,q1), (q1,a,q1), (q1,c,q2); q0: q0; F: q2]

def dfa3 := TotalDFA[Q3: q0,q1,q2; A; Delta: (q0,a,q0), (q0,b,q1), (q1,a,q1), (q1,c,q2); q0: q0; F: q2]

#eval dfa2
#eval dfa1

end TotalDFAExamples

namespace NFAExamples

def nfa2 := NFA[Q_: q0,q1,q2; Sigma_: a,b,c; Delta: (q0,a,q0), (q0,a,q2), (q0,b,q1), (q1,a,q1), (q1,c,q2); Q0: q0,q1; F: q2,q0]

def nfa3 := NFA[Q4: q0,q1,q2; A; Delta: (q0,a,q0), (q0,b,q1), (q1,a,q1), (q1,c,q2); Q0: q0; F: q2]

#eval nfa2.test_strings ["aaabc","bc","","baaaaac"]

end NFAExamples
