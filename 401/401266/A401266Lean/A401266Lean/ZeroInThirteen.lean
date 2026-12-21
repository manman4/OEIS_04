import A401266Lean.ThirteenPicks

/-! A common transversal gives a fixed point of internal degree zero. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {W S : Points} {M N : Family}

theorem Layout.common (g : Layout W {y} M) (j : PairsOn (W \ {y}) N) :
    ∃ S, Picks W {y} M S ∧ Free N S := by
  obtain ⟨A,B,e,_,_,ma,mb,na,_⟩ := g.pairs.bisect j (by
    rw [← g.full,g.pairs.union_card]; omega)
  have aw : A ⊆ W \ {y} := by rw [← e]; exact subset_union_left
  have yw := g.fixed (mem_singleton_self _)
  have away (p : Points) (ps : p ⊆ W \ {y}) : p ∩ insert y A = p ∩ A := by
    ext a
    simp only [mem_inter,mem_insert]
    exact ⟨fun h => ⟨h.1,h.2.resolve_left (fun he =>
      (mem_sdiff.mp (ps h.1)).2 (mem_singleton.mpr he))⟩,fun h => ⟨h.1,Or.inr h.2⟩⟩
  refine ⟨insert y A,⟨insert_subset yw (aw.trans sdiff_subset),
    singleton_subset_iff.mpr (mem_insert_self _ _),?_⟩,?_⟩
  · intro p hp
    have ps := g.pairs.sub p hp
    rw [away _ ps]
    have le : (p ∩ A).card ≤ 2 := (card_le_card inter_subset_left).trans (g.pairs.size p hp).le
    have n2 : (p ∩ A).card ≠ 2 := fun ec => ma p hp (inter_eq_left.mp
      (eq_of_subset_of_card_le inter_subset_left (by rw [ec,g.pairs.size _ hp])))
    have pos : 0 < (p ∩ A).card := by
      by_contra! hn
      apply mb p hp
      intro z hz
      have hm := ps hz
      rw [← e] at hm
      exact (mem_union.mp hm).resolve_left (fun za => (not_lt_of_ge hn)
        (card_pos.mpr ⟨z,mem_inter.mpr ⟨hz,za⟩⟩))
    omega
  · intro p hp hs
    apply na p hp
    apply inter_eq_left.mp
    rw [← away _ (j.sub _ hp)]
    exact inter_eq_left.mpr hs

theorem System.zero_from_free (h : System V H) (ws : S ⊆ insert y W)
    (fr : Free (row H W y) S) : degree (restrict H S) y = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro t ht
  obtain ⟨ht,hy⟩ := mem_filter.mp ht
  obtain ⟨ht,ts⟩ := mem_restrict.mp ht
  have tw : t.erase y ⊆ W := fun _ hz =>
    (mem_insert.mp (ws (ts (mem_erase.mp hz).2))).resolve_left (mem_erase.mp hz).1
  exact fr _ (mem_row.mpr ⟨tw,by rw [card_erase_of_mem hy,h.triple _ ht],
    by rwa [insert_erase hy]⟩) ((erase_subset _ _).trans ts)

theorem System.zero_selection (h : System V H) (g : Layout W {y} M) :
    ∃ S, Picks W {y} M S ∧ degree (restrict H S) y = 0 := by
  have ny : y ∉ W \ {y} := fun hm => (mem_sdiff.mp hm).2 (mem_singleton_self _)
  obtain ⟨S,s,fr⟩ := g.common (h.row_pairs ny)
  refine ⟨S,s,h.zero_from_free ?_ fr⟩
  intro z hz
  by_cases e : z = y
  · exact mem_insert.mpr (Or.inl e)
  exact mem_insert_of_mem (mem_sdiff.mpr ⟨s.sub hz,fun he => e (mem_singleton.mp he)⟩)

end A401266Lean
