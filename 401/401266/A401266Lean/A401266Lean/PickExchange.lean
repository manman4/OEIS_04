import A401266Lean.Transversals

/-! Exchanging a selected endpoint for its partner. Distinct selected endpoints have distinct partners. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {W S P : Points} {M : Family} {z : ℕ}

theorem Picks.exchange (g : Layout W U M) (s : Picks W U M S)
    (hz : z ∈ S \ U) : ∃ y ∈ W \ S, paired M z y ∧ Picks W U M (insert y (S.erase z)) := by
  obtain ⟨zs,zu⟩ := mem_sdiff.mp hz
  obtain ⟨w,hw,e⟩ := g.pairs.partner g.full (mem_sdiff.mpr ⟨s.sub zs,zu⟩)
  have wn : w ∉ S := fun ws => (s.free g) _ e.2 (insert_subset zs (singleton_subset_iff.mpr ws))
  refine ⟨w,mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1,wn⟩,e,insert_subset (mem_sdiff.mp hw).1
    ((erase_subset _ _).trans s.sub),?_,?_⟩
  · intro a ha
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun eq => zu (eq ▸ ha),s.fixed ha⟩)
  intro p hp
  by_cases he : p = {z,w}
  · rw [he]
    apply card_eq_one.mpr
    refine ⟨w,?_⟩
    ext a
    simp only [mem_inter,mem_insert,mem_singleton,mem_erase]
    grind
  have dis : Disjoint p ({z,w} : Points) := g.pairs.sep hp e.2 he
  have eq : p ∩ insert w (S.erase z) = p ∩ S := by
    ext a
    by_cases ha : a ∈ p
    · have ne := disjoint_left.mp dis ha
      simp only [mem_inter,mem_insert,mem_erase,mem_singleton] at ne ⊢
      tauto
    simp [ha]
  rw [eq,s.one _ hp]

theorem System.completion_bound (h : System V H) (P : Points) (Y : Points)
    (out : ∀ y ∈ Y, y ∉ P) (hits : ∀ y ∈ Y, (row H P y).Nonempty) :
    Y.card ≤ (unused (restrict H P) P).card := by
  let F := row H P
  have dis : (Y : Set ℕ).PairwiseDisjoint F :=
    fun _ ha _ _ ne => h.rows_disjoint (out _ ha) ne
  have sub : Y.biUnion F ⊆ unused (restrict H P) P := by
    intro p hp
    obtain ⟨y,hy,hm⟩ := mem_biUnion.mp hp
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(mem_row.mp hm).1,(mem_row.mp hm).2.1⟩,
      (h.row_unused (out _ hy) hm).2⟩
  apply le_trans _ (card_le_card sub)
  rw [card_biUnion dis]
  calc
    Y.card = ∑ _y ∈ Y, 1 := by simp
    _ ≤ ∑ y ∈ Y, (F y).card := sum_le_sum fun y hy => card_pos.mpr (hits _ hy)

theorem System.exchange_clean (h : System V H) (g : Layout W U M)
    (s : Picks W U M S) (hu : U.card = 3) (ps : P ⊆ S)
    (pc : P.card = 8) (hc : (restrict H P).card = 8) :
    ∃ z ∈ P, ∃ y ∈ W \ S, Picks W U M (insert y (S.erase z)) ∧ row H P y = ∅ := by
  classical
  have cnt := (h.restrictTo P).pair_count
  rw [pc,hc,show Nat.choose 8 2 = 28 by decide] at cnt
  have ex : ∀ z : ℕ, ∃ y, z ∈ P \ U → y ∈ W \ S ∧ paired M z y ∧
      Picks W U M (insert y (S.erase z)) := by
    intro z
    by_cases hz : z ∈ P \ U
    · obtain ⟨y,hy,e,t⟩ := s.exchange g (mem_sdiff.mpr
        ⟨ps (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩)
      exact ⟨y,fun _ => ⟨hy,e,t⟩⟩
    exact ⟨0,fun hm => (hz hm).elim⟩
  let f := fun z => Classical.choose (ex z)
  have spec z (hz : z ∈ P \ U) : f z ∈ W \ S ∧ paired M z (f z) ∧
      Picks W U M (insert (f z) (S.erase z)) := Classical.choose_spec (ex z) hz
  have inj : Set.InjOn f (P \ U : Points) := by
    intro a ha b hb e
    have ea := (spec a ha).2.1
    have eb := (spec b hb).2.1
    rw [← e] at eb
    have rule := g.pairs.rule
    have va := mem_sdiff.mpr ⟨s.sub (ps (mem_sdiff.mp ha).1),(mem_sdiff.mp ha).2⟩
    have vb := mem_sdiff.mpr ⟨s.sub (ps (mem_sdiff.mp hb).1),(mem_sdiff.mp hb).2⟩
    have vf := g.pairs.sub _ ea.2 (show f a ∈ ({a,f a} : Points) by simp)
    exact rule.uniq _ vf _ va _ vb (rule.sym _ va _ vf ea) (rule.sym _ vb _ vf eb)
  by_contra! hn
  have le := h.completion_bound P ((P \ U).image f) (by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact fun yp => (mem_sdiff.mp (spec z hz).1).2 (ps yp)) (by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (hn z (mem_sdiff.mp hz).1 _ (spec z hz).1 (spec z hz).2.2))
  rw [card_image_of_injOn inj] at le
  have := le_card_sdiff U P
  omega

end A401266Lean
