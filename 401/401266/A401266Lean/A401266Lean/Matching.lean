import A401266Lean.Deletion

/-! Perfect matchings of finite graphs with arbitrary vertex labels.
The vertex labels will themselves be blocks of a triple system. -/

namespace A401266Lean.Matching
open Finset

variable {α : Type} [DecidableEq α] {V p : Finset α} {G : Finset (Finset α)} {a b : α}

def star (G : Finset (Finset α)) (a : α) := G.filter fun p => a ∈ p

def deg (G : Finset (Finset α)) (a : α) := (star G a).card

def Perfect (V : Finset α) (G : Finset (Finset α)) : Prop :=
  ∃ M ⊆ G, (M : Set (Finset α)).PairwiseDisjoint id ∧ M.biUnion id = V

theorem size {M : Finset (Finset α)} (hg : G ⊆ V.powersetCard 2) (hm : M ⊆ G)
    (hd : (M : Set (Finset α)).PairwiseDisjoint id) (he : M.biUnion id = V) :
    M.card * 2 = V.card := by
  have hs : ∀ p ∈ M, (id p).card = 2 :=
    fun _ hp => (mem_powersetCard.mp (hg (hm hp))).2
  rw [← he,card_biUnion hd,sum_const_nat hs]

theorem deg_sum (hg : G ⊆ V.powersetCard 2) :
    ∑ a ∈ V, deg G a = G.card * 2 := by
  unfold deg star
  simp only [card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  simp only [← sum_filter,← card_eq_sum_ones]
  apply sum_const_nat
  intro p hp
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (hg hp)
  have eq : V.filter (fun a => a ∈ p) = p := by
    ext; rw [mem_filter]; exact and_iff_right_of_imp fun ha => hs ha
  rwa [eq]

def away (G : Finset (Finset α)) (p : Finset α) :=
  G.filter fun e => Disjoint e p

theorem away_sub (hg : G ⊆ V.powersetCard 2) :
    away G p ⊆ (V \ p).powersetCard 2 := by
  intro e he
  obtain ⟨he,hd⟩ := mem_filter.mp he
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (hg he)
  exact mem_powersetCard.mpr ⟨fun _ hx => mem_sdiff.mpr ⟨hs hx,disjoint_left.mp hd hx⟩,hc⟩

theorem away_count (hp : ({a,b} : Finset α) ∈ G) :
    G.card + 1 ≤ (away G {a,b}).card + (deg G a + deg G b) := by
  have he : away G {a,b} = G \ (star G a ∪ star G b) := by
    ext e
    simp [away,star,disjoint_insert_right,disjoint_singleton_right]
    tauto
  have pos : 0 < (star G a ∩ star G b).card := card_pos.mpr
    ⟨{a,b},mem_inter.mpr ⟨mem_filter.mpr ⟨hp,by simp⟩,mem_filter.mpr ⟨hp,by simp⟩⟩⟩
  have := card_union_add_card_inter (star G a) (star G b)
  have sub : star G a ∪ star G b ⊆ G := union_subset (filter_subset _ _) (filter_subset _ _)
  rw [he,card_sdiff_of_subset sub]
  unfold deg
  omega

theorem join (hg : G ⊆ V.powersetCard 2) (hp : p ∈ G)
    (hm : Perfect (V \ p) (away G p)) : Perfect V G := by
  obtain ⟨M,hs,hd,he⟩ := hm
  have dis : ∀ e ∈ M, Disjoint e p := fun e h => (mem_filter.mp (hs h)).2
  refine ⟨insert p M,insert_subset hp (hs.trans (filter_subset _ _)),?_,?_⟩
  · intro e ha f hb hn
    rcases mem_insert.mp ha with rfl|he1 <;> rcases mem_insert.mp hb with rfl|he2
    · exact (hn rfl).elim
    · exact (dis f he2).symm
    · exact dis e he1
    · exact hd he1 he2 hn
  · rw [biUnion_insert,id,he,union_comm,sdiff_union_of_subset (mem_powersetCard.mp (hg hp)).1]

theorem two (hg : G ⊆ V.powersetCard 2) (hv : V.card = 2) (hc : 1 ≤ G.card) :
    Perfect V G := by
  obtain ⟨p,hp⟩ := card_pos.mp hc
  obtain ⟨hs,he⟩ := mem_powersetCard.mp (hg hp)
  have eq := eq_of_subset_of_card_le hs (by omega)
  subst p
  refine ⟨{V},singleton_subset_iff.mpr hp,?_,by simp⟩
  intro a ha b hb hn
  exact (hn ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim

end A401266Lean.Matching
