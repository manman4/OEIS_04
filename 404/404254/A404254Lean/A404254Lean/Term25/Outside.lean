import A404254Lean.Term25.High

/-! Two successive choices outside a four-clique of the ten non-neighbours. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s C R : Vertices} {x y v : ℕ}

theorem three_links (a : SeesTwo G s) (m : v ∈ s) (p : C ⊆ G.miss s v) (c : C.card = 4)
    (u : x ∈ G.miss s v \ C) (w : y ∈ G.miss s v \ C) (d : x ≠ y) (e : ¬G.adj x y) :
    3 ≤ (G.nbr C x).card + (G.nbr C y).card := by
  obtain ⟨hx,ox⟩ := mem_sdiff.mp u
  obtain ⟨hy,oy⟩ := mem_sdiff.mp w
  obtain ⟨mx,xv,ex⟩ := mem_filter.mp hx
  have my : y ∈ G.miss s v ∩ G.miss s x :=
    mem_inter.mpr ⟨hy,mem_filter.mpr ⟨(mem_filter.mp hy).1,d.symm,e⟩⟩
  have t := a.matching m mx xv.symm ex my
  have q : C \ (G.nbr C x ∪ G.nbr C y) ⊆ G.miss (G.miss s v ∩ G.miss s x) y := by
    intro i h
    obtain ⟨l,z⟩ := mem_sdiff.mp h
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨p l,mem_filter.mpr ⟨(mem_filter.mp (p l)).1,
      fun eq => ox (eq ▸ l),fun r => z (mem_union_left _ (mem_filter.mpr ⟨l,r⟩))⟩⟩,
      fun eq => oy (eq ▸ l),fun r => z (mem_union_right _ (mem_filter.mpr ⟨l,r⟩))⟩
  have b := (card_le_card q).trans t
  rw [card_sdiff_of_subset (union_subset (G.nbr_subset ..) (G.nbr_subset ..)),c] at b
  have := card_union_le (G.nbr C x) (G.nbr C y)
  omega

theorem second_link (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (p : C ⊆ G.miss s v) (c : C.card = 4) (q : R ⊆ G.miss s v \ C)
    (h : 5 ≤ R.card) : ∃ x ∈ R, 2 ≤ (G.nbr C x).card := by
  obtain ⟨x,u,y,w,d,e⟩ := exists_nonedge (free_sub
    (Subset.trans q (Subset.trans sdiff_subset (G.miss_subset ..))) b.free) h
  have l := three_links a m p c (q u) (q w) d e
  by_cases i : 2 ≤ (G.nbr C x).card
  · exact ⟨x,u,i⟩
  exact ⟨y,w,by omega⟩

theorem strong_weak (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (p : C ⊆ G.miss s v) (c : C.card = 4) (n : (G.miss s v).card = 10) :
    ∃ x ∈ G.miss s v \ C, 2 ≤ (G.nbr C x).card ∧
      ∃ y ∈ (G.miss s v \ C).erase x, 2 ≤ (G.nbr C y).card := by
  have l : (G.miss s v \ C).card = 6 := by rw [card_sdiff_of_subset p,n,c]
  obtain ⟨x,u,z⟩ := second_link b a m p c (Subset.refl _) (by omega)
  exact ⟨x,u,z,second_link b a m p c (erase_subset x _) (by rw [card_erase_of_mem u,l])⟩

end A404254Lean.Term25
