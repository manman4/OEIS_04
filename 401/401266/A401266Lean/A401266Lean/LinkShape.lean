import A401266Lean.SeparateLinks

/-! A link reaching just A and B has two pairs crossing between them. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

structure LinkShape (R : Family) (A B : Points) (o : ℕ) : Prop where
  size : R.card = 3
  three : A.card = 3
  sep : (R : Set Points).PairwiseDisjoint id
  outside : o ∉ A
  ab : ∀ p ∈ R, o ∉ p → (p ∩ A).Nonempty ∧ (p ∩ B).Nonempty
  either : ∀ p ∈ R, (p ∩ A).Nonempty ∨ (p ∩ B).Nonempty
  narrow : ∀ p ∈ R, ¬ p ⊆ A
  pair : ∀ p ∈ R, p.card = 2

theorem ThreeGroups.shape {S A B : Points} {K R : Family} {o : ℕ}
    (g : ThreeGroups S K R) (ho : S \ K.biUnion id = {o})
    (ha : A ∈ K) (hb : B ∈ K) (he : reached K R = {A,B}) : LinkShape R A B o := by
  have out := mem_sdiff.mp (show o ∈ S \ K.biUnion id by rw [ho]; simp)
  have aux (p : Points) (hp : p ∈ R) (z : ℕ) (hz : z ∈ p) (ne : z ≠ o) : z ∈ A ∨ z ∈ B := by
    have hu : z ∈ K.biUnion id := by
      by_contra hn
      have hm := mem_sdiff.mpr ⟨(g.sub _ hp).1 hz,hn⟩
      rw [ho] at hm
      exact ne (mem_singleton.mp hm)
    obtain ⟨t,ht,hm⟩ := mem_biUnion.mp hu
    have hr : t ∈ reached K R := mem_reached.mpr ⟨ht,p,hp,z,mem_inter.mpr ⟨hz,hm⟩⟩
    rw [he,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact Or.inl hm
    · exact Or.inr hm
  refine ⟨g.pairs,g.sys.triple _ ha,g.matching,fun h => out.2 (mem_biUnion.mpr ⟨_,ha,h⟩),
    ?_,?_,fun _ hp => g.cross _ hp _ ha,fun _ hp => (g.sub _ hp).2⟩
  · intro p hp hn
    obtain ⟨z,hz,na⟩ := not_subset.mp (g.cross _ hp _ ha)
    obtain ⟨w,hw,nb⟩ := not_subset.mp (g.cross _ hp _ hb)
    exact ⟨⟨w,mem_inter.mpr ⟨hw,(aux _ hp w hw (fun e => hn (e ▸ hw))).resolve_right nb⟩⟩,
      ⟨z,mem_inter.mpr ⟨hz,(aux _ hp z hz (fun e => hn (e ▸ hz))).resolve_left na⟩⟩⟩
  · intro p hp
    obtain ⟨t,ht⟩ := g.single hp
    have hr : t ∈ reached K R := mem_biUnion.mpr ⟨_,hp,ht⟩
    rw [he,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact Or.inl (mem_filter.mp ht).2
    · exact Or.inr (mem_filter.mp ht).2

namespace LinkShape
variable {A B p q : Points} {R : Family} {o : ℕ} (s : LinkShape R A B o)
include s

theorem other (hp : p ∈ R) :
    ∃ q r, q ≠ r ∧ q ≠ p ∧ r ≠ p ∧ R = {q,r,p} := by
  obtain ⟨q,r,ne,e⟩ := card_eq_two.mp (show (R.erase p).card = 2 by
    rw [card_erase_of_mem hp,s.size])
  refine ⟨q,r,ne,(mem_erase.mp (show q ∈ R.erase p by rw [e]; simp)).1,
    (mem_erase.mp (show r ∈ R.erase p by rw [e]; simp)).1,?_⟩
  rw [← insert_erase hp,e]
  ext z
  simp only [mem_insert,mem_singleton]
  tauto

theorem avoid (hp : p ∈ R) (hq : q ∈ R) (ne : q ≠ p) {z : ℕ} (hz : z ∈ p) : z ∉ q :=
  fun hm => disjoint_left.mp (s.sep hq hp ne) hm hz

theorem two_good :
    ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ R = {p,q,r} ∧ o ∉ p ∧ o ∉ q := by
  by_cases h : o ∈ R.biUnion id
  · obtain ⟨r,hr,ho⟩ := mem_biUnion.mp h
    obtain ⟨p,q,pq,pr,qr,e⟩ := s.other hr
    exact ⟨p,q,r,pq,pr,qr,e,s.avoid hr (by rw [e]; simp) pr ho,
      s.avoid hr (by rw [e]; simp) qr ho⟩
  obtain ⟨p,q,r,pq,pr,qr,e⟩ := card_eq_three.mp s.size
  exact ⟨p,q,r,pq,pr,qr,e,fun hp => h (mem_biUnion.mpr ⟨p,by rw [e]; simp,hp⟩),
    fun hq => h (mem_biUnion.mpr ⟨q,by rw [e]; simp,hq⟩)⟩

end LinkShape

end A401266Lean
