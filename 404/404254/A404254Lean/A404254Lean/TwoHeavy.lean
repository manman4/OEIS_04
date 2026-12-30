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

theorem threeLinkType (n : C.card = 4) (mx : x ∈ R) (d : (G.nbr C x).card = 3) :
    ∃ i ∈ C, G.nbr C x = C.erase i := by
  obtain ⟨i',mi,e⟩ := h.missesSome n mx
  refine ⟨i',mi,eq_of_subset_of_card_le ?_ ?_⟩
  · intro l ml
    obtain ⟨s',r⟩ := mem_filter.mp ml
    exact mem_erase.mpr ⟨fun eq => e (eq ▸ r),s'⟩
  · rw [card_erase_of_mem mi,n,d]

theorem twoHeavy (n : C.card = 4) (mx : x ∈ R) (my : y ∈ R) (mz : z ∈ R)
    (xy : G.compl.adj x y) (xz : G.compl.adj x z) (yz : G.compl.adj y z) :
    ∃ l ∈ ({x,y,z} : Vertices), ∃ r ∈ ({x,y,z} : Vertices), l ≠ r ∧
      ∃ i ∈ C, ∃ j ∈ C, i ≠ j ∧ G.nbr C l = C.erase i ∧ G.nbr C r = C.erase j := by
  by_cases ex : (G.nbr C x).card = 2
  · obtain ⟨i',mi,j',mj,d,e,f⟩ := h.distinctTypes n mx my mz xy xz yz ex
    exact ⟨y,by simp,z,by simp,yz.1,i',(mem_filter.mp mi).1,j',(mem_filter.mp mj).1,d,e,f⟩
  by_cases ey : (G.nbr C y).card = 2
  · obtain ⟨i',mi,j',mj,d,e,f⟩ := h.distinctTypes n my mx mz (G.compl.symm xy) yz xz ey
    exact ⟨x,by simp,z,by simp,xz.1,i',(mem_filter.mp mi).1,j',(mem_filter.mp mj).1,d,e,f⟩
  have bx := h.linkTwo n mx my mz xy xz yz
  have by' := h.linkTwo n my mx mz (G.compl.symm xy) yz xz
  have sx := h.linkSmall mx
  have sy := h.linkSmall my
  obtain ⟨i',mi,e⟩ := h.threeLinkType n mx (by omega)
  obtain ⟨j',mj,f⟩ := h.threeLinkType n my (by omega)
  refine ⟨x,by simp,y,by simp,xy.1,i',mi,j',mj,?_,e,f⟩
  rintro rfl
  have off : ¬G.adj x i' := fun w' =>
    notMem_erase i' C (e ▸ (show i' ∈ G.nbr C x from mem_filter.mpr ⟨mi,w'⟩))
  have b' := h.separateMiss n mx my mz xy xz yz mi off
  exact notMem_erase i' C (f ▸ (show i' ∈ G.nbr C y from mem_filter.mpr ⟨mi,b'⟩))

end FarPair

end A404254Lean.Graph
