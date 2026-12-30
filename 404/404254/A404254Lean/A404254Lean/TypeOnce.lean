import A404254Lean.TwoLinks

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

variable {V C R T : Vertices}

namespace FarPair
variable (h : G.FarPair V C R u v)
include h

theorem restSubset : R ⊆ V := fun _ m => (h.rmem m).1

theorem typeOnce (n : C.card = 4) (mx : x ∈ R) (my : y ∈ G.miss R x)
    (mz : z ∈ G.miss R x) (mi : i ∈ C)
    (ey : G.nbr C y = C.erase i) (ez : G.nbr C z = C.erase i) : y = z := by
  obtain ⟨ry,dy,ny⟩ := mem_filter.mp my
  obtain ⟨rz,dz,nz⟩ := mem_filter.mp mz
  by_contra d
  by_cases edge : G.adj y z
  · have f := nbr_free (show z ∈ G.nbr V y from
      mem_filter.mpr ⟨h.restSubset rz,edge⟩) (nbr_free (h.restSubset ry) h.free)
    have sub : C.erase i ⊆ G.nbr (G.nbr V y) z := by
      intro l ml
      have hy : l ∈ G.nbr C y := by rw [ey]; exact ml
      have hz : l ∈ G.nbr C z := by rw [ez]; exact ml
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(h.cmem (mem_erase.mp ml).2).1,
        (mem_filter.mp hy).2⟩,(mem_filter.mp hz).2⟩
    have b' := f _ sub (clique_sub (erase_subset ..) h.farClique)
    rw [card_erase_of_mem mi,n] at b'
    omega
  · have off : ¬G.adj y i := fun w' =>
      notMem_erase i C (ey ▸ (show i ∈ G.nbr C y from mem_filter.mpr ⟨mi,w'⟩))
    have e := h.separateMiss n ry rz mx ⟨d,edge⟩ ⟨dy,fun l => ny (G.symm l)⟩
      ⟨dz,fun l => nz (G.symm l)⟩ mi off
    exact notMem_erase i C (ez ▸ (show i ∈ G.nbr C z from mem_filter.mpr ⟨mi,e⟩))

theorem edgeType (n : C.card = 4) (mx : x ∈ R) (sz : (G.nbr C x).card = 2)
    (mi : i ∈ G.nbr C x) (my : y ∈ G.miss R x) (mz : z ∈ G.miss R x)
    (off : G.compl.adj y z) : G.nbr C y = C.erase i ∨ G.nbr C z = C.erase i := by
  obtain ⟨ry,dy,ny⟩ := mem_filter.mp my
  obtain ⟨rz,dz,nz⟩ := mem_filter.mp mz
  obtain ⟨j',mj,k',mk,d,ey,ez⟩ := h.distinctTypes n mx ry rz ⟨dy.symm,ny⟩ ⟨dz.symm,nz⟩ off sz
  have eq : ({j',k'} : Vertices) = G.nbr C x := eq_of_subset_of_card_le
    (by simp [insert_subset_iff,mj,mk]) (by simp [sz,d])
  rw [← eq,mem_insert,mem_singleton] at mi
  rcases mi with rfl|rfl
  · exact .inl ey
  · exact .inr ez

theorem noTwoLink (n : C.card = 4) (mx : x ∈ R) (sz : (G.nbr C x).card = 2) : False := by
  obtain ⟨i',mi⟩ := card_pos.mp (show 0 < (G.nbr C x).card by omega)
  let B := (G.miss R x).filter (fun w' => G.nbr C w' = C.erase i')
  have small : B.card ≤ 1 := card_le_one.mpr (by
    intro y' my z' mz
    exact h.typeOnce n mx (mem_filter.mp my).1 (mem_filter.mp mz).1
      (mem_filter.mp mi).1 (mem_filter.mp my).2 (mem_filter.mp mz).2)
  have cl : G.clique (G.miss R x \ B) := by
    intro y' my z' mz d
    obtain ⟨dy,ny⟩ := mem_sdiff.mp my
    obtain ⟨dz,nz⟩ := mem_sdiff.mp mz
    by_contra e
    exact (h.edgeType n mx sz mi dy dz ⟨d,e⟩).elim
      (fun r => ny (mem_filter.mpr ⟨dy,r⟩)) (fun r => nz (mem_filter.mpr ⟨dz,r⟩))
  have b' := h.free _ (Subset.trans sdiff_subset
    (Subset.trans (G.miss_subset R x) h.restSubset)) cl
  have r := h.farRestSize
  have k' := h.restBound mx
  rw [card_sdiff_of_subset (show B ⊆ G.miss R x from filter_subset ..)] at b'
  omega

end FarPair

end A404254Lean.Graph
