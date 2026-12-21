import A401266Lean.LinkCover

/-! Two links can use the same two points in their covers. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LinkShape
variable {A B C : Points} {R P : Family} {o : ℕ} (s : LinkShape R A B o)
include s

theorem with_spare (ho : o ∈ R.biUnion id) :
    ∃ D : Points, D ⊆ A ∧ D.card = 2 ∧ ∀ a ∈ D, LinkCovered R B a o := by
  obtain ⟨r,hr,orr⟩ := mem_biUnion.mp ho
  obtain ⟨p,q,pq,pr,qr,e⟩ := s.other hr
  have hp : p ∈ R := by rw [e]; simp
  have hq : q ∈ R := by rw [e]; simp
  obtain ⟨⟨a,ha⟩,pb⟩ := s.ab _ hp (s.avoid hr hp pr orr)
  obtain ⟨⟨b,hb⟩,qb⟩ := s.ab _ hq (s.avoid hr hq qr orr)
  obtain ⟨ap,aa⟩ := mem_inter.mp ha
  obtain ⟨bq,ba⟩ := mem_inter.mp hb
  have ne : a ≠ b := fun eq => s.avoid hq hp pq bq (eq ▸ ap)
  refine ⟨{a,b},insert_subset aa (singleton_subset_iff.mpr ba),
    card_eq_two.mpr ⟨_,_,ne,rfl⟩,?_⟩
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · apply make_cover _ ap orr qb
    rw [e]
    ext t
    simp only [mem_insert,mem_singleton]
    tauto
  · apply make_cover _ bq orr pb
    rw [e]
    ext t
    simp only [mem_insert,mem_singleton]
    tauto

theorem joint (t : LinkShape P A C o) :
    ∃ a ∈ A, ∃ b, LinkCovered R B a b ∧ LinkCovered P C a b := by
  by_cases hs : o ∈ R.biUnion id
  · by_cases ht : o ∈ P.biUnion id
    · obtain ⟨D,da,dc,hd⟩ := s.with_spare hs
      obtain ⟨E,ea,ec,he⟩ := t.with_spare ht
      have common : (D ∩ E).Nonempty := by
        have cap := card_le_card (union_subset da ea)
        have := card_union_add_card_inter D E
        have := s.three
        apply card_pos.mp
        omega
      obtain ⟨a,ha⟩ := common
      obtain ⟨ad,ae⟩ := mem_inter.mp ha
      exact ⟨a,da ad,o,hd a ad,he a ae⟩
    obtain ⟨a,ha,b,hb,ne,hc⟩ := s.choose_two
    exact ⟨a,ha,b,hc,t.any_two ht ha hb ne⟩
  obtain ⟨a,ha,b,hb,ne,hc⟩ := t.choose_two
  exact ⟨a,ha,b,s.any_two hs ha hb ne,hc⟩

end LinkShape

end A401266Lean
