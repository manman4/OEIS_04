import A401266Lean.TwelveIsolation

/-! Complete a matching on an even finite set by pairing unused points. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

structure PairsOn (V : Points) (R : Family) : Prop where
  sub : ∀ p ∈ R, p ⊆ V
  size : ∀ p ∈ R, p.card = 2
  sep : (R : Set Points).PairwiseDisjoint id

namespace PairsOn
variable {R : Family} (g : PairsOn V R)
include g

theorem union_sub : R.biUnion id ⊆ V := by
  intro z hz
  obtain ⟨p,hp,hm⟩ := mem_biUnion.mp hz
  exact g.sub _ hp hm

theorem union_card : (R.biUnion id).card = R.card * 2 := by
  rw [card_biUnion g.sep]
  exact sum_const_nat (fun _ hp => g.size _ hp)

theorem augment (hx : x ∈ V \ R.biUnion id) (hy : y ∈ V \ R.biUnion id) (ne : x ≠ y) :
    PairsOn V (insert {x,y} R) ∧ ({x,y} : Points) ∉ R := by
  have away (p : Points) (hp : p ∈ R) : Disjoint ({x,y} : Points) p := by
    apply disjoint_left.mpr
    intro z hz hm
    have hu : z ∈ R.biUnion id := mem_biUnion.mpr ⟨p,hp,hm⟩
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact (mem_sdiff.mp hx).2 hu
    · exact (mem_sdiff.mp hy).2 hu
  refine ⟨⟨?_,?_,?_⟩,fun h => (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨_,h,mem_insert_self _ _⟩)⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl|hm
    · exact insert_subset (mem_sdiff.mp hx).1 (singleton_subset_iff.mpr (mem_sdiff.mp hy).1)
    exact g.sub _ hm
  · intro p hp
    rcases mem_insert.mp hp with rfl|hm
    · exact card_eq_two.mpr ⟨_,_,ne,rfl⟩
    exact g.size _ hm
  · intro p hp q hq pq
    rcases mem_insert.mp hp with rfl|h
    · exact away _ ((mem_insert.mp hq).resolve_left pq.symm)
    rcases mem_insert.mp hq with rfl|k
    · exact (away _ h).symm
    exact g.sep h k pq

theorem complete (he : V.card % 2 = 0) :
    ∃ M : Family, R ⊆ M ∧ PairsOn V M ∧ M.biUnion id = V := by
  suffices aux : ∀ n : ℕ, ∀ P : Family, PairsOn V P → V.card ≤ P.card * 2 + n →
      ∃ M : Family, P ⊆ M ∧ PairsOn V M ∧ M.biUnion id = V from
    aux V.card R g (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P h le
    by_cases hc : V.card ≤ P.card * 2
    · exact ⟨P,Subset.rfl,h,eq_of_subset_of_card_le h.union_sub (by rw [h.union_card]; exact hc)⟩
    have big : 1 < (V \ P.biUnion id).card := by
      rw [card_sdiff_of_subset h.union_sub,h.union_card]
      omega
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp big
    obtain ⟨g',hn⟩ := h.augment hx hy ne
    obtain ⟨M,sub,gm,hm⟩ := ih (n-1) (by omega) _ g' (by rw [card_insert_of_notMem hn]; omega)
    exact ⟨M,(subset_insert _ _).trans sub,gm,hm⟩

end PairsOn

end A401266Lean
