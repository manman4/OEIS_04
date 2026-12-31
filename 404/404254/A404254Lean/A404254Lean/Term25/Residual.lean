import A404254Lean.Term25.Parity

/-! Consequences of the absence of independent fours after deleting the center. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s H M I : Vertices} {x y z : ℕ}

theorem miss_clique (a : G.alphaLE s 3) (m : x ∈ s) (p : y ∈ G.miss s x) :
    G.clique (G.miss s x ∩ G.miss s y) := by
  have k := miss_alpha (miss_alpha a m) p
  have sub : G.miss s x ∩ G.miss s y ⊆ G.miss (G.miss s x) y :=
    fun _ h => mem_filter.mpr ⟨(mem_inter.mp h).1,(mem_filter.mp (mem_inter.mp h).2).2⟩
  intro i hi j hj ne'
  by_contra e
  have := k _ (insert_subset (sub hi) (singleton_subset_iff.mpr (sub hj))) (indep_pair e)
  simp [ne'] at this

theorem inside_missing (a : G.alphaLE s 3) (m : x ∈ s) (p : y ∈ G.miss s x)
    (t : M ⊆ s) : G.clique (G.miss M x ∩ G.miss M y) :=
  clique_sub (inter_subset_inter (filter_subset_filter _ t) (filter_subset_filter _ t))
    (miss_clique a m p)

theorem miss_pair (a : G.alphaLE s 3) (m : x ∈ s) (p : y ∈ G.miss s x)
    (t : M ⊆ s) (f : G.free s 5) :
    (G.miss M x ∩ G.miss M y).card ≤ 4 ∧
    (∀ z ∈ G.miss s x ∩ G.miss s y, z ∉ M →
      (G.miss M x ∩ G.miss M y).card ≤ 3) := by
  have sub : G.miss M x ∩ G.miss M y ⊆ G.miss s x ∩ G.miss s y :=
    inter_subset_inter (filter_subset_filter _ t) (filter_subset_filter _ t)
  have small := f _ (Subset.trans inter_subset_left (G.miss_subset s x)) (miss_clique a m p)
  refine ⟨(card_le_card sub).trans (Nat.le_of_lt_succ small),?_⟩
  intro z hz out
  have l := card_le_card (insert_subset hz sub)
  rw [card_insert_of_notMem (show z ∉ G.miss M x ∩ G.miss M y from fun h => out (mem_filter.mp (mem_inter.mp h).1 |>.1))] at l
  omega

theorem miss_row (a : G.alphaLE s 3) (m : x ∈ s) (t : M ⊆ s) (f : G.free s 5)
    (p : y ∈ G.miss M x) :
    G.alphaLE (G.miss M x) 2 ∧ ((G.miss M x) \ G.nbr M y).card ≤ 5 := by
  have q : y ∈ G.miss s x := filter_subset_filter _ t p
  refine ⟨alpha_sub (filter_subset_filter _ t) (miss_alpha a m),?_⟩
  have k := (miss_pair a m q t f).1
  have sub : G.miss M x \ G.nbr M y ⊆ insert y (G.miss M x ∩ G.miss M y) := by
    intro i hi
    obtain ⟨l,r⟩ := mem_sdiff.mp hi
    by_cases e : i = y
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_inter.mpr ⟨l,mem_filter.mpr ⟨(mem_filter.mp l).1,e,
      fun h => r (mem_filter.mpr ⟨(mem_filter.mp l).1,h⟩)⟩⟩)
  exact (card_le_card sub).trans ((card_insert_le ..).trans (by omega))

theorem column_pair (a : G.alphaLE s 3) (m : x ∈ s) (p : y ∈ G.miss s x)
    (t : H ⊆ s) (f : G.free H 4) (n : H.card = 12) (ox : x ∉ H) (oy : y ∉ H)
    {u v : ℕ} (hu : (G.nbr H x).card ≤ u) (hv : (G.nbr H y).card ≤ v) : 9 ≤ u + v := by
  have k := f _ (Subset.trans inter_subset_left (G.miss_subset H x)) (inside_missing a m p t)
  have sub : H \ (G.nbr H x ∪ G.nbr H y) ⊆ G.miss H x ∩ G.miss H y := by
    intro i hi
    obtain ⟨h,l⟩ := mem_sdiff.mp hi
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨h,fun e => ox (e ▸ h),
      fun e => l (mem_union_left _ (mem_filter.mpr ⟨h,e⟩))⟩,
      mem_filter.mpr ⟨h,fun e => oy (e ▸ h),
      fun e => l (mem_union_right _ (mem_filter.mpr ⟨h,e⟩))⟩⟩
  have l := card_le_card sub
  rw [card_sdiff_of_subset (union_subset (G.nbr_subset ..) (G.nbr_subset ..))] at l
  have := card_union_le (G.nbr H x) (G.nbr H y)
  omega

theorem triple_cover (a : G.alphaLE s 3) (t : I ⊆ s) (c : I.card = 3)
    (i : G.indep I) (h : z ∈ s) (out : z ∉ I) : ∃ x ∈ I, G.adj x z := by
  by_contra e
  have sub : I ⊆ G.miss s z :=
    fun x k => mem_filter.mpr ⟨t k,fun eq => out (eq ▸ k),fun r => e ⟨x,k,G.symm r⟩⟩
  have := miss_alpha a h _ sub i
  omega

end A404254Lean.Term25
