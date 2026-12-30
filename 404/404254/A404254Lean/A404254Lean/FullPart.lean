import A404254Lean.SideBound

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

variable {V C R T : Vertices}

namespace FarPair

noncomputable def fullPart (G : Graph) (C R : Vertices) :=
  R.filter fun x => (G.nbr C x).card = 3
noncomputable def partAt (G : Graph) (C R : Vertices) (i : ℕ) :=
  R.filter fun x => G.nbr C x = C.erase i
noncomputable def remPart (G : Graph) (C R : Vertices) (x : ℕ) :=
  G.miss R x \ fullPart G C R
noncomputable def losses (G : Graph) (C R : Vertices) (x : ℕ) :=
  (G.miss R x ∩ fullPart G C R).card

variable (h : G.FarPair V C R u v) (n : C.card = 3)
include h n

omit h in
theorem fullAdj (m : x ∈ fullPart G C R) (mi : i ∈ C) : G.adj x i := by
  have eq := eq_of_subset_of_card_le (G.nbr_subset C x)
    (by rw [n,(mem_filter.mp m).2])
  exact (mem_filter.mp (show i ∈ G.nbr C x by rw [eq]; exact mi)).2

theorem fullInd : G.indep (fullPart G C R) := by
  intro l ml r mr e
  have sl := h.restSubset (mem_filter.mp ml).1
  have sr := h.restSubset (mem_filter.mp mr).1
  have f := nbr_free (show r ∈ G.nbr V l from mem_filter.mpr ⟨sr,e⟩) (nbr_free sl h.free)
  have sub : C ⊆ G.nbr (G.nbr V l) r := fun _ mi =>
    mem_filter.mpr ⟨mem_filter.mpr ⟨(h.cmem mi).1,fullAdj n ml mi⟩,fullAdj n mr mi⟩
  exact (f C sub h.farClique).ne n

theorem fullSize : (fullPart G C R).card ≤ 3 :=
  alpha_three h.free h.hit (by rw [h.size]; decide) _
    (Subset.trans (filter_subset ..) h.restSubset) (h.fullInd n)

theorem fewLoss (mx : x ∈ R) : losses G C R x ≤ 2 := by
  have m : G.miss R x ∩ fullPart G C R ⊆ G.miss R x := inter_subset_left
  have d := alpha_three h.free h.hit (by rw [h.size]; decide) _
    (insert_subset (h.restSubset mx) (Subset.trans m (Subset.trans (G.miss_subset ..) h.restSubset)))
    (miss_indep_extend m (indep_sub inter_subset_right (h.fullInd n)))
  rw [card_insert_of_notMem (miss_excludes m)] at d
  exact Nat.le_of_succ_le_succ d

omit h n in
theorem remCount (G : Graph) (C R : Vertices) (x : ℕ) :
    (remPart G C R x).card + losses G C R x = (G.miss R x).card := by
  unfold losses remPart
  exact card_sdiff_add_card_inter _ _

omit h in
theorem partAtType (mx : x ∈ R) (sz : (G.nbr C x).card = 2) :
    ∃ i ∈ C, x ∈ partAt G C R i := by
  obtain ⟨i',mi⟩ := card_pos.mp (show 0 < (C \ G.nbr C x).card by
    rw [card_sdiff_of_subset (nbr_subset ..),n,sz]; decide)
  obtain ⟨ci,off⟩ := mem_sdiff.mp mi
  refine ⟨i',ci,mem_filter.mpr ⟨mx,eq_of_subset_of_card_le ?_ ?_⟩⟩
  · intro l ml
    exact mem_erase.mpr ⟨fun eq => off (eq ▸ ml),(mem_filter.mp ml).1⟩
  · rw [card_erase_of_mem ci,n,sz]

end FarPair

end A404254Lean.Graph
