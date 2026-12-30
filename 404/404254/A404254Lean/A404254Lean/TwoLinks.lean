import A404254Lean.FourMiss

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

theorem linkTwo (n : C.card = 4) (mx : x ∈ R) (my : y ∈ R) (mz : z ∈ R)
    (xy : G.compl.adj x y) (xz : G.compl.adj x z) (yz : G.compl.adj y z) :
    2 ≤ (G.nbr C x).card := by
  obtain ⟨i',mi,j',mj,d,_⟩ := h.otherTypes n mx my mz xy xz yz
  exact (show ({i',j'} : Vertices).card = 2 by simp [d]).symm.le.trans
    (card_le_card (by simp [insert_subset_iff,mi,mj]))

theorem secondType (n : C.card = 4) (mx : x ∈ R) (my : y ∈ R) (mz : z ∈ R)
    (xy : G.compl.adj x y) (xz : G.compl.adj x z) (yz : G.compl.adj y z)
    (sz : (G.nbr C x).card = 2) :
    ∃ i ∈ G.nbr C x, G.nbr C y = C.erase i := by
  obtain ⟨i',mi,j',mj,d,e,f⟩ := h.otherTypes n mx my mz xy xz yz
  have eq : ({i',j'} : Vertices) = G.nbr C x := eq_of_subset_of_card_le
    (by simp [insert_subset_iff,mi,mj]) (by simp [sz,d])
  refine ⟨i',mi,?_⟩
  ext k'
  rw [nbr,mem_filter,mem_erase]
  constructor
  · rintro ⟨m,b'⟩
    exact ⟨fun l => e (l ▸ b'),m⟩
  · rintro ⟨d',m⟩
    refine ⟨m,?_⟩
    by_contra g
    have b' := h.separateMiss n my mx mz (G.compl.symm xy) yz xz m g
    have c' := h.separateMiss n my mz mx yz (G.compl.symm xy) (G.compl.symm xz) m g
    have l : k' ∈ G.nbr C x := mem_filter.mpr ⟨m,b'⟩
    rw [← eq,mem_insert,mem_singleton] at l
    exact f ((l.resolve_left d') ▸ c')

theorem distinctTypes (n : C.card = 4) (mx : x ∈ R) (my : y ∈ R) (mz : z ∈ R)
    (xy : G.compl.adj x y) (xz : G.compl.adj x z) (yz : G.compl.adj y z)
    (sz : (G.nbr C x).card = 2) :
    ∃ i ∈ G.nbr C x, ∃ j ∈ G.nbr C x, i ≠ j ∧
      G.nbr C y = C.erase i ∧ G.nbr C z = C.erase j := by
  obtain ⟨i',mi,e⟩ := h.secondType n mx my mz xy xz yz sz
  obtain ⟨j',mj,f⟩ := h.secondType n mx mz my xz xy (G.compl.symm yz) sz
  refine ⟨i',mi,j',mj,?_,e,f⟩
  rintro rfl
  have m := (mem_filter.mp mi).1
  have off : ¬G.adj y i' := fun w' =>
    notMem_erase i' C (e ▸ (show i' ∈ G.nbr C y from mem_filter.mpr ⟨m,w'⟩))
  have b' := h.separateMiss n my mz mx yz (G.compl.symm xy) (G.compl.symm xz) m off
  exact notMem_erase i' C (f ▸ (show i' ∈ G.nbr C z from mem_filter.mpr ⟨m,b'⟩))

end FarPair

end A404254Lean.Graph
