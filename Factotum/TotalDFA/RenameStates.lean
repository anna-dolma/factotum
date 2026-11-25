import FormaleSystemeInLean.Lecture4
import Std.Data.DHashMap

-- ∀ a, ∃ p ∈ mapping, p.fst = a
-- ∀ b, ∃ p ∈ mapping, p.snd = b
-- ∀ p1 p2 ∈ mapping,

def Std.HashMap.reverse {α : Type u} {β : Type v} [BEq α] [BEq β] [Hashable α] [Hashable β] (m : HashMap α β) : HashMap β α :=
  Std.HashMap.ofList (m.keys.filterMap (fun k => match m[k]? with
    | none => none
    | some v => (v,k)
  ))

#check Std.HashMap.getElem_ofList_of_mem

theorem Std.HashMap.mem_ofList_of_mem_list {α : Type u} {β : Type v} [BEq α] [Hashable α] (l : List (α × β)) (m : HashMap α β) (a : α) (b : β) : (a,b) ∈ l -> (ofList l)[a]?.isSome := by

  sorry

theorem Std.HashMap.get_reverse_eq {α : Type u} {β : Type v} [DecidableEq α] [BEq β] [Hashable α] [Hashable β] (m : HashMap α β) (a : α) (b : β) (a_mem : a ∈ m) : m[a] = b -> (m.reverse)[b]?.isEqSome a := by
  unfold reverse
  intro b_eq

  have aux : (b,a) ∈ (m.keys.filterMap (fun k => match m[k]? with
    | none => none
    | some v => (v,k)
  )) := by
    simp; exists a
    constructor; assumption; grind


  simp at aux


  sorry

structure FintypeBijection (α : Type u) (β : Type v) [BEq α] [Hashable α] [Fintype α] [Fintype β] where
  mapping : Std.HashMap α β
  bijective : ∀ a, a ∈ mapping ∧ ∀ b, b ∈ mapping.keys

namespace FintypeBijection

variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]

theorem mapping_get_isSome [DecidableEq α] [Hashable α] (f : FintypeBijection α β) (a : α) : f.mapping[a]?.isSome := by
  have := f.bijective; grind

theorem reversed_mapping_get_isSome [BEq α] [Hashable α] [BEq β] [Hashable β] (f : FintypeBijection α β) (b : β) : f.mapping.reverse[b]?.isSome := by
  have := f.bijective
  unfold Std.HashMap.reverse

  sorry

def map_elem [DecidableEq α] [Hashable α] (f : FintypeBijection α β) (a : α) : β :=
  (f.mapping[a]?).get (by have aux := f.bijective; grind)

def get_preimage [BEq α] [Hashable α] [BEq β] [Hashable β] (f : FintypeBijection α β) (b : β) : α :=
  ((f.mapping.reverse)[b]?).get (by sorry)

end FintypeBijection

variable {Q : Type u} {Sigma : Type v} [Fintype Q] [Fintype Sigma]

def TotalDFA.rename_states {Q' : Type w} [Fintype Q'] [DecidableEq Q] [Hashable Q] (M : TotalDFA Q Sigma) (f : FintypeBijection Q Q') : TotalDFA Q' Sigma where
  δ := fun q a =>

    sorry
  q0 := f.map_elem M.q0
  F := M.F.map (f.map_elem · )
