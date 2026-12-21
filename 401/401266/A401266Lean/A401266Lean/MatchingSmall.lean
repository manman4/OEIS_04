import A401266Lean.Matching

/-! Four vertices by complementation. For a subcubic graph on six
vertices, find an edge of small degree sum by double counting. -/

namespace A401266Lean.Matching
open Finset

variable {α : Type} [DecidableEq α] {V p : Finset α} {G : Finset (Finset α)} {a b : α}

theorem four (hg : G ⊆ V.powersetCard 2) (hv : V.card = 4) (he : 4 ≤ G.card) :
    Perfect V G := by
  let comp := fun p => V \ p
  have hi : Set.InjOn comp G := by
    intro p hp q hq eq
    have hp' := (mem_powersetCard.mp (hg hp)).1
    have hq' := (mem_powersetCard.mp (hg hq)).1
    have eq' := congrArg comp eq
    have inv {U : Finset α} (hs : U ⊆ V) : comp (comp U) = U := by
      ext a
      simp only [comp,mem_sdiff]
      exact ⟨fun ha => by by_contra hn; exact ha.2 ⟨ha.1,hn⟩,
        fun ha => ⟨hs ha,fun hn => hn.2 ha⟩⟩
    rwa [inv hp',inv hq'] at eq'
  have hs : G ∪ G.image comp ⊆ V.powersetCard 2 := by
    apply union_subset hg
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨sub,hc⟩ := mem_powersetCard.mp (hg hp)
    exact mem_powersetCard.mpr ⟨sdiff_subset,by unfold comp; rw [card_sdiff_of_subset sub,hv,hc]⟩
  have hl := card_le_card hs
  rw [card_powersetCard,hv,show Nat.choose 4 2 = 6 by decide] at hl
  have cnt := card_union_add_card_inter G (G.image comp)
  rw [card_image_of_injOn hi] at cnt
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (G ∩ G.image comp).card by omega)
  obtain ⟨hq,hq'⟩ := mem_inter.mp hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq'
  obtain ⟨sub,hc⟩ := mem_powersetCard.mp (hg hp)
  exact join hg hp (two (away_sub hg) (by rw [card_sdiff_of_subset sub,hv,hc])
    (card_pos.mpr ⟨_,mem_filter.mpr ⟨hq,disjoint_sdiff_self_left⟩⟩))

theorem incident (hg : G ⊆ V.powersetCard 2) (ha : 1 ≤ deg G a) :
    ∃ b ∈ V, ({a,b} : Finset α) ∈ G := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (star G a).card from ha)
  obtain ⟨hp,ha⟩ := mem_filter.mp hp
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (hg hp)
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp hc
  rcases mem_insert.mp ha with rfl|hy
  · exact ⟨y,hs (by simp),hp⟩
  · obtain rfl := mem_singleton.mp hy
    exact ⟨x,hs (by simp),by rwa [show ({a,x} : Finset α) = {x,a} by ext; simp [or_comm]]⟩

theorem seven_edges (hg : G ⊆ V.powersetCard 2) (hv : V.card = 6)
    (he : G.card = 7) (hd : ∀ a ∈ V, 2 ≤ deg G a ∧ deg G a ≤ 3) :
    ∃ a, ∃ b, ({a,b} : Finset α) ∈ G ∧ deg G a + deg G b ≤ 4 := by
  let H := V.filter fun a => deg G a = 3
  have cnt : (∑ a ∈ V, deg G a) = V.card * 2 + H.card := by
    calc
      _ = ∑ a ∈ V, (2 + if deg G a = 3 then 1 else 0) := by
        apply sum_congr rfl
        intro x hx
        have := hd x hx
        split <;> omega
      _ = _ := by
        unfold H
        rw [sum_add_distrib,sum_const_nat (m:=2) (fun _ _ => rfl),
          ← sum_filter,← card_eq_sum_ones]
  rw [deg_sum hg,he,hv] at cnt
  by_contra! hn
  have sub : G ⊆ H.biUnion (star G) := by
    intro e hm
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp (hg hm)
    obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp hc
    have ha := hs (mem_insert_self _ _)
    have hb := hs (by simp : b ∈ ({a,b} : Finset α))
    have := hn a b hm
    have := hd _ ha
    have := hd _ hb
    rcases (show deg G a = 3 ∨ deg G b = 3 by omega) with h|h
    · exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,h⟩,mem_filter.mpr ⟨hm,by simp⟩⟩
    · exact mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hb,h⟩,mem_filter.mpr ⟨hm,by simp⟩⟩
  have cap := (card_le_card sub).trans card_biUnion_le
  have h3 : ∀ a ∈ H, (star G a).card = 3 := fun _ ha => (mem_filter.mp ha).2
  rw [sum_const_nat h3] at cap
  omega

end A401266Lean.Matching
