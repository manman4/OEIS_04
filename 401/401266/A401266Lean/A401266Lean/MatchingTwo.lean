import A401266Lean.Matching

/-! Four edges of a subcubic graph contain two disjoint edges.
Otherwise three edges form a star and a fourth avoids its centre, or all lie on a triangle. -/

namespace A401266Lean.Matching
open Finset

variable {α : Type} [DecidableEq α] {V p : Finset α} {G : Finset (Finset α)} {a b : α}

theorem two_disjoint (hg : G ⊆ V.powersetCard 2) (he : 4 ≤ G.card)
    (hd : ∀ x ∈ V, deg G x ≤ 3) :
    ∃ p ∈ G, ∃ q ∈ G, Disjoint p q := by
  by_contra! hn
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < G.card by omega)
  obtain ⟨q,hq'⟩ := card_pos.mp (show 0 < (G.erase p).card by
    rw [card_erase_of_mem hp]; omega)
  obtain ⟨ne,hq⟩ := mem_erase.mp hq'
  obtain ⟨a,ha,ha'⟩ := not_disjoint_iff.mp (hn p hp q hq)
  have pair (e : Finset α) (hm : e ∈ G) (hx : a ∈ e) :
      ∃ y, y ≠ a ∧ e = {a,y} := by
    obtain ⟨y,hy⟩ := card_eq_one.mp (show (e.erase a).card = 1 by
      rw [card_erase_of_mem hx,(mem_powersetCard.mp (hg hm)).2])
    have hne := (mem_erase.mp (show y ∈ e.erase a by rw [hy]; simp)).1
    exact ⟨y,hne,by rw [← hy,insert_erase hx]⟩
  obtain ⟨b,ba,rfl⟩ := pair p hp ha
  obtain ⟨c,ca,rfl⟩ := pair q hq ha'
  have bc : b ≠ c := by rintro rfl; exact ne rfl
  have third : ∃ e ∈ G, a ∉ e := by
    by_contra! all
    have hs : G ⊆ star G a := fun e hm => mem_filter.mpr ⟨hm,all e hm⟩
    have := (card_le_card hs).trans (hd a ((mem_powersetCard.mp (hg hp)).1 ha))
    omega
  obtain ⟨e,hm,miss⟩ := third
  have hit (s : Finset α) (hs : s ∈ G) (x y : α) (hxy : ({x,y} : Finset α) ∈ G)
      (hx : x ∉ s) : y ∈ s := by
    obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp (hn s hs _ hxy)
    rcases mem_insert.mp hz' with rfl|hy
    · exact (hx hz).elim
    · exact (mem_singleton.mp hy) ▸ hz
  have eq (s : Finset α) (hs : s ∈ G) (ha : a ∉ s) : ({b,c} : Finset α) = s := by
    apply eq_of_subset_of_card_le (insert_subset (hit s hs a b hp ha)
      (singleton_subset_iff.mpr (hit s hs a c hq ha)))
    rw [(mem_powersetCard.mp (hg hs)).2,card_eq_two.mpr ⟨_,_,bc,rfl⟩]
  have hbc : ({b,c} : Finset α) ∈ G := by rwa [eq e hm miss]
  have sub : G ⊆ ({a,b,c} : Finset α).powersetCard 2 := by
    intro s hs
    refine mem_powersetCard.mpr ⟨?_,(mem_powersetCard.mp (hg hs)).2⟩
    by_cases has : a ∈ s
    · obtain ⟨y,_,rfl⟩ := pair s hs has
      obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp (hn _ hs _ hbc)
      have hza : z ≠ a := by rintro rfl; simp [ba.symm,ca.symm] at hz'
      have zy := mem_singleton.mp ((mem_insert.mp hz).resolve_left hza)
      exact insert_subset (by simp) (singleton_subset_iff.mpr (mem_insert_of_mem (zy ▸ hz')))
    · rw [← eq s hs has]
      exact subset_insert _ _
  have le := card_le_card sub
  rw [card_powersetCard,card_eq_three.mpr ⟨_,_,_,ba.symm,ca.symm,bc,rfl⟩,
    show Nat.choose 3 2 = 3 by decide] at le
  omega

end A401266Lean.Matching
