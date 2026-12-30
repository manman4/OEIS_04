import A404254Lean.FullPart

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

variable {V C R T : Vertices}

namespace FarPair
variable (h : G.FarPair V C R u v) (n : C.card = 3)
include h n

omit h in
theorem nonFull (m : x ∈ R) (off : x ∉ fullPart G C R) :
    ∃ i ∈ C, ¬G.adj x i := by
  by_contra! e
  have eq : G.nbr C x = C := eq_of_subset_of_card_le (nbr_subset ..)
    (card_le_card (show C ⊆ G.nbr C x from fun i mi => mem_filter.mpr ⟨mi,e i mi⟩))
  exact off (mem_filter.mpr ⟨m,by rw [eq,n]⟩)

theorem tripletLinks (mx : x ∈ R) (my : y ∈ R) (mz : z ∈ R)
    (ox : x ∉ fullPart G C R) (oy : y ∉ fullPart G C R) (oz : z ∉ fullPart G C R)
    (xy : G.compl.adj x y) (xz : G.compl.adj x z) (yz : G.compl.adj y z) :
    (G.nbr C x).card = 2 := by
  obtain ⟨i',mi,e⟩ := nonFull n my oy
  obtain ⟨j',mj,f⟩ := nonFull n mz oz
  have u' := h.separateAt (by omega) (nonFull n mz oz) my mx mz (G.compl.symm xy) yz xz mi e
  have v' := h.separateAt (by omega) (nonFull n my oy) mz mx my (G.compl.symm xz)
    (G.compl.symm yz) xy mj f
  have r := h.separateAt (by omega) (nonFull n mx ox) my mz mx yz (G.compl.symm xy)
    (G.compl.symm xz) mi e
  have d : i' ≠ j' := fun eq => f (eq ▸ r)
  have sub : ({i',j'} : Vertices) ⊆ G.nbr C x := by
    simp [insert_subset_iff,nbr,mi,mj,u',v']
  have k' := card_le_card sub
  rw [show ({i',j'} : Vertices).card = 2 by simp [d]] at k'
  have ne' : (G.nbr C x).card ≠ 3 := fun b' => ox (mem_filter.mpr ⟨mx,b'⟩)
  have := h.linkSmall mx
  omega

omit h n in
theorem remMem (m : y ∈ remPart G C R x) :
    y ∈ R ∧ y ∉ fullPart G C R ∧ G.compl.adj x y := by
  obtain ⟨my,oy⟩ := mem_sdiff.mp m
  obtain ⟨ry,d,e⟩ := mem_filter.mp my
  exact ⟨ry,oy,d.symm,e⟩

theorem lightRem (mx : x ∈ R) (d : (G.nbr C x).card ≤ 1) :
    G.clique (remPart G C R x) := by
  intro l ml r mr e
  obtain ⟨rl,ol,xl⟩ := remMem ml
  obtain ⟨rr,or',xr⟩ := remMem mr
  have ox : x ∉ fullPart G C R := fun b' => d.not_gt
    (by rw [(mem_filter.mp b').2]; decide)
  by_contra f
  have := h.tripletLinks n mx rl rr ox ol or' xl xr ⟨e,f⟩
  omega

theorem lightLoss (mx : x ∈ R) (d : (G.nbr C x).card ≤ 1) :
    (remPart G C R x).card ≤ 4 ∧
    1 + (G.nbr C x).card + both G u v x ≤ losses G C R x := by
  have l := h.free _ (fun _ m => h.restSubset (remMem m).1) (h.lightRem n mx d)
  have r := remCount G C R x
  have k' := h.missFloor n mx
  omega

end FarPair

end A404254Lean.Graph
