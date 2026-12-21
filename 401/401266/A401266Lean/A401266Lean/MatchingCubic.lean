import A401266Lean.MatchingSmall

/-! A low degree sum edge reduces the six-vertex case to four.
Deleting an arbitrary edge and its endpoints reduces the cubic case to six. -/

namespace A401266Lean.Matching
open Finset

variable {α : Type} [DecidableEq α] {V p : Finset α} {G : Finset (Finset α)} {a b : α}

theorem six (hg : G ⊆ V.powersetCard 2) (hv : V.card = 6)
    (he : 7 ≤ G.card) (hd : ∀ a ∈ V, 1 ≤ deg G a ∧ deg G a ≤ 3) : Perfect V G := by
  have step (a b : α) (hp : ({a,b} : Finset α) ∈ G)
      (hc : deg G a + deg G b + 3 ≤ G.card) : Perfect V G := by
    obtain ⟨hs,hn⟩ := mem_powersetCard.mp (hg hp)
    exact join hg hp (four (away_sub hg) (by rw [card_sdiff_of_subset hs,hv,hn])
      (by have := away_count hp; omega))
  by_cases low : ∃ a ∈ V, deg G a + 6 ≤ G.card
  · obtain ⟨a,ha,le⟩ := low
    obtain ⟨b,hb,hp⟩ := incident hg (hd a ha).1
    exact step _ _ hp (by have := hd b hb; omega)
  push Not at low
  have le : G.card ≤ 8 := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < V.card by omega)
    have := low _ ha
    have := hd _ ha
    omega
  have h7 : G.card = 7 := by
    by_contra hn
    have eq : ∀ a ∈ V, deg G a = 3 := by
      intro a ha
      have := low _ ha
      have := hd _ ha
      omega
    have := deg_sum hg
    rw [sum_const_nat eq,hv] at this
    omega
  obtain ⟨a,b,hp,hs⟩ := seven_edges hg hv h7
    (fun a ha => ⟨by have := low a ha; omega,(hd a ha).2⟩)
  exact step a b hp (by omega)

theorem remaining_degree (hg : G ⊆ V.powersetCard 2) {u : α} (hu : u ∉ p) :
    deg G u ≤ deg (away G p) u + p.card ∧ deg (away G p) u ≤ deg G u := by
  have sub : star (away G p) u ⊆ star G u := by
    intro e he
    obtain ⟨he,hm⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp he).1,hm⟩
  have lost : star G u \ star (away G p) u ⊆ p.image (fun v => ({u,v} : Finset α)) := by
    intro e he
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    obtain ⟨he,hm⟩ := mem_filter.mp he
    have nd : ¬ Disjoint e p := fun h => hn (mem_filter.mpr ⟨mem_filter.mpr ⟨he,h⟩,hm⟩)
    obtain ⟨v,hv,hp⟩ := not_disjoint_iff.mp nd
    have ne : u ≠ v := fun eq => hu (eq.symm ▸ hp)
    have hs : ({u,v} : Finset α) ⊆ e := insert_subset hm (singleton_subset_iff.mpr hv)
    exact mem_image.mpr ⟨v,hp,eq_of_subset_of_card_le hs (by
      rw [(mem_powersetCard.mp (hg he)).2,card_eq_two.mpr ⟨_,_,ne,rfl⟩])⟩
  have le := (card_le_card lost).trans card_image_le
  rw [card_sdiff_of_subset sub] at le
  unfold deg
  exact ⟨by omega,card_le_card sub⟩

theorem eight (hg : G ⊆ V.powersetCard 2) (hv : V.card = 8)
    (hd : ∀ a ∈ V, deg G a = 3) : Perfect V G := by
  have cnt := deg_sum hg
  rw [sum_const_nat hd,hv] at cnt
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨b,hb,hp⟩ := incident hg (a:=a) (by rw [hd _ ha]; decide)
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (hg hp)
  have le := away_count hp
  rw [hd _ ha,hd _ hb] at le
  apply join hg hp
  apply six (away_sub hg) (by rw [card_sdiff_of_subset hs,hv,hc]) (by omega)
  intro u hu
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
  have := remaining_degree hg hn
  rw [hd _ hu,hc] at this
  omega

end A401266Lean.Matching
