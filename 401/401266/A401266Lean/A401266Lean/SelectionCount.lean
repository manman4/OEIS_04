import A401266Lean.TenInEleven

/-! Counting all transversals containing a prescribed set. Exchanging one endpoint gives a bijection between the two orientations. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {W S : Points} {M : Family}

noncomputable def selections (W U : Points) (M : Family) (T : Points) : Family := by
  classical
  exact W.powerset.filter (fun S => Picks W U M S ∧ T ⊆ S)

theorem mem_selections : S ∈ selections W U M T ↔ Picks W U M S ∧ T ⊆ S := by
  classical
  unfold selections
  rw [mem_filter,mem_powerset]
  exact and_iff_right_of_imp (fun h => h.1.sub)

namespace Layout
variable (g : Layout W U M)
include g

theorem has_selection : (selections W U M ∅).Nonempty := by
  obtain ⟨A,B,e,_,_,a,b,_,_⟩ := g.pairs.bisect g.pairs (by
    rw [← g.full,g.pairs.union_card]; omega)
  have aw : A ⊆ W \ U := by rw [← e]; exact subset_union_left
  refine ⟨U ∪ A,mem_selections.mpr ⟨⟨union_subset g.fixed (aw.trans sdiff_subset),
    subset_union_left,?_⟩,empty_subset _⟩⟩
  intro p hp
  have eq : p ∩ (U ∪ A) = p ∩ A := by
    ext z
    simp only [mem_inter,mem_union]
    exact ⟨fun h => ⟨h.1,h.2.resolve_left (mem_sdiff.mp (g.pairs.sub _ hp h.1)).2⟩,
      fun h => ⟨h.1,Or.inr h.2⟩⟩
  rw [eq]
  have le : (p ∩ A).card ≤ 2 := (card_le_card inter_subset_left).trans (g.pairs.size p hp).le
  have n2 : (p ∩ A).card ≠ 2 := fun ec => a p hp (inter_eq_left.mp
    (eq_of_subset_of_card_le inter_subset_left (by rw [ec,g.pairs.size _ hp])))
  have pos : 0 < (p ∩ A).card := by
    by_contra! hn
    apply b p hp
    intro z hz
    have hm := g.pairs.sub _ hp hz
    rw [← e] at hm
    exact (mem_union.mp hm).resolve_left (fun za => (not_lt_of_ge hn)
      (card_pos.mpr ⟨z,mem_inter.mpr ⟨hz,za⟩⟩))
  omega

theorem switch (xy : paired M x y) (nx : x ∉ T) :
    (selections W U M (insert x T)).card ≤ (selections W U M (insert y T)).card := by
  let f := fun S : Points => insert y (S.erase x)
  have inside := g.pairs.sub _ xy.2
  have xv := inside (mem_insert_self _ _)
  have yv := inside (show y ∈ ({x,y} : Points) by simp)
  apply card_le_card_of_injOn f
  · intro S hs
    obtain ⟨s,hsub⟩ := mem_selections.mp hs
    have xs := hsub (mem_insert_self _ _)
    obtain ⟨z,hz,ez,new⟩ := s.exchange g (mem_sdiff.mpr ⟨xs,(mem_sdiff.mp xv).2⟩)
    have zv := g.pairs.sub _ ez.2 (show z ∈ ({x,z} : Points) by simp)
    have eq := g.pairs.rule.uniq _ xv _ zv _ yv ez xy
    subst z
    exact mem_selections.mpr ⟨new,insert_subset_insert _ (fun w hw =>
      mem_erase.mpr ⟨fun e => nx (e ▸ hw),hsub (mem_insert_of_mem hw)⟩)⟩
  · have back (S : Points) (hs : S ∈ selections W U M (insert x T)) :
        insert x ((f S).erase y) = S := by
      obtain ⟨s,hsub⟩ := mem_selections.mp hs
      have xs := hsub (mem_insert_self _ _)
      have ny : y ∉ S := fun ys => s.free g _ xy.2
        (insert_subset xs (singleton_subset_iff.mpr ys))
      unfold f
      rw [erase_insert (fun hy => ny (mem_erase.mp hy).2),insert_erase xs]
    intro A ha B hb he
    exact (back A ha).symm.trans ((congrArg (fun C : Points => insert x (C.erase y)) he).trans
      (back B hb))

end Layout

end A401266Lean
