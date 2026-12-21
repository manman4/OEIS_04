import A401266Lean.Touch

/-! Hall conditions on one or two pairs and the obstruction for all three. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace ThreeGroups
variable {S p q : Points} {K R : Family} (g : ThreeGroups S K R)
include g

theorem spare : (S \ K.biUnion id).card ≤ 1 := by
  have sub : K.biUnion id ⊆ S := by
    intro z hz
    obtain ⟨t,ht,hm⟩ := mem_biUnion.mp hz
    exact g.sys.inside _ ht hm
  rw [card_sdiff_of_subset sub,card_biUnion g.sep,sum_const_nat (f:=fun t : Points => (id t).card) (m:=3)
    (fun t ht => g.sys.triple t ht),g.size]
  have := g.small
  omega

theorem single (hp : p ∈ R) : (touches K p).Nonempty := by
  by_contra hn
  have hs : p ⊆ S \ K.biUnion id := by
    intro z hz
    refine mem_sdiff.mpr ⟨(g.sub p hp).1 hz,?_⟩
    intro hm
    obtain ⟨t,ht,hm⟩ := mem_biUnion.mp hm
    exact hn ⟨t,mem_filter.mpr ⟨ht,⟨z,mem_inter.mpr ⟨hz,hm⟩⟩⟩⟩
  have := (card_le_card hs).trans g.spare
  rw [(g.sub p hp).2] at this
  omega

theorem double (hp : p ∈ R) (hq : q ∈ R) (ne : p ≠ q) :
    2 ≤ (touches K p ∪ touches K q).card := by
  by_contra! hn
  obtain ⟨t,ht⟩ := g.single hp
  have one := card_le_one.mp (Nat.le_of_lt_succ hn)
  have aux (u : Points) (hu : u ∈ R) (hs : touches K u ⊆ touches K p ∪ touches K q) :
      ∃ z ∈ u, z ∈ S \ K.biUnion id := by
    obtain ⟨z,hz,zn⟩ := not_subset.mp (g.cross _ hu t (mem_filter.mp ht).1)
    refine ⟨z,hz,mem_sdiff.mpr ⟨(g.sub _ hu).1 hz,?_⟩⟩
    intro hm
    obtain ⟨v,hv,hzv⟩ := mem_biUnion.mp hm
    have eq := one v (hs (mem_filter.mpr ⟨hv,⟨z,mem_inter.mpr ⟨hz,hzv⟩⟩⟩)) t
      (mem_union_left _ ht)
    exact zn (eq ▸ (show z ∈ v from hzv))
  obtain ⟨a,ha,sa⟩ := aux _ hp subset_union_left
  obtain ⟨b,hb,sb⟩ := aux _ hq subset_union_right
  have eq := card_le_one.mp g.spare _ sa _ sb
  subst b
  exact disjoint_left.mp (g.matching hp hq ne) ha hb

theorem reps_cover (hc : 3 ≤ (reached K R).card) :
    ∃ C : Points, C.card ≤ 3 ∧ Covers K C ∧ Covers R C := by
  obtain ⟨a,b,c,ab,ac,bc,hr⟩ := card_eq_three.mp g.pairs
  have ha : a ∈ R := by rw [hr]; simp
  have hb : b ∈ R := by rw [hr]; simp
  have hd : c ∈ R := by rw [hr]; simp
  have eq : reached K R = touches K a ∪ touches K b ∪ touches K c := by
    rw [hr,reached,biUnion_insert,biUnion_insert,singleton_biUnion,union_assoc]
  rw [eq] at hc
  obtain ⟨A,hA,B,hB,D,hD,AB,AD,BD⟩ := three_reps (g.single ha) (g.single hb) (g.single hd)
    (g.double ha hb ab) (g.double ha hd ac) (g.double hb hd bc) hc
  obtain ⟨hA,u,hu⟩ := mem_filter.mp hA
  obtain ⟨hB,v,hv⟩ := mem_filter.mp hB
  obtain ⟨hD,w,hw⟩ := mem_filter.mp hD
  have hk : ({A,B,D} : Family) = K := by
    apply eq_of_subset_of_card_le
    · intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> assumption
    · rw [card_eq_three.mpr ⟨_,_,_,AB,AD,BD,rfl⟩,g.size]
  refine ⟨{u,v,w},?_,?_,?_⟩
  · have := card_insert_le u {v,w}
    have := card_insert_le v {w}
    simp only [card_singleton] at *
    omega
  · rw [← hk]
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact ⟨u,(mem_inter.mp hu).2,by simp⟩
    · exact ⟨v,(mem_inter.mp hv).2,by simp⟩
    · exact ⟨w,(mem_inter.mp hw).2,by simp⟩
  · rw [hr]
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact ⟨u,(mem_inter.mp hu).1,by simp⟩
    · exact ⟨v,(mem_inter.mp hv).1,by simp⟩
    · exact ⟨w,(mem_inter.mp hw).1,by simp⟩

end ThreeGroups

end A401266Lean
