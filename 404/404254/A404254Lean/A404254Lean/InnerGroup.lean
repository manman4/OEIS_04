import A404254Lean.TripletLinks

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
theorem partInfo (mi : i ∈ C) (m : x ∈ partAt G C R i) :
    x ∈ R ∧ (G.nbr C x).card = 2 ∧ ¬G.adj x i := by
  obtain ⟨r,e⟩ := mem_filter.mp m
  exact ⟨r,by rw [e,card_erase_of_mem mi,n],fun f =>
    notMem_erase i C (e ▸ (show i ∈ G.nbr C x from mem_filter.mpr ⟨mi,f⟩))⟩

theorem remOff (mx : x ∈ R) (d : (G.nbr C x).card = 2)
    (my : y ∈ remPart G C R x) (mz : z ∈ remPart G C R x)
    (yz : G.compl.adj y z) :
    ∃ i ∈ G.nbr C x, ∃ j ∈ G.nbr C x, i ≠ j ∧
      y ∈ partAt G C R i ∧ z ∈ partAt G C R j ∧ G.nbr C x = {i,j} := by
  obtain ⟨ry,oy,xy⟩ := remMem my
  obtain ⟨rz,oz,xz⟩ := remMem mz
  have ox : x ∉ fullPart G C R := fun b' => by
    have := (mem_filter.mp b').2
    omega
  obtain ⟨i',mi,p'⟩ := partAtType n ry
    (h.tripletLinks n ry mx rz oy ox oz (G.compl.symm xy) yz xz)
  obtain ⟨j',mj,q'⟩ := partAtType n rz
    (h.tripletLinks n rz mx ry oz ox oy (G.compl.symm xz) (G.compl.symm yz) xy)
  have e := (partInfo n mi p').2.2
  have f := (partInfo n mj q').2.2
  have vi : i' ∈ G.nbr C x := mem_filter.mpr ⟨mi,
    h.separateAt (by omega) (nonFull n rz oz) ry mx rz (G.compl.symm xy) yz xz mi e⟩
  have vj : j' ∈ G.nbr C x := mem_filter.mpr ⟨mj,
    h.separateAt (by omega) (nonFull n ry oy) rz mx ry (G.compl.symm xz) (G.compl.symm yz) xy mj f⟩
  have r := h.separateAt (by omega) (nonFull n mx ox) ry rz mx yz (G.compl.symm xy)
    (G.compl.symm xz) mi e
  have k' : i' ≠ j' := fun eq => f (eq ▸ r)
  exact ⟨i',vi,j',vj,k',p',q',(eq_of_subset_of_card_le
    (by simp [insert_subset_iff,vi,vj]) (by simp [k',d])).symm⟩

theorem innerGroup (mx : x ∈ R) (d : (G.nbr C x).card = 2)
    (mi : i ∈ G.nbr C x) :
    G.clique (remPart G C R x ∩ partAt G C R i) ∧
    G.clique (remPart G C R x \ partAt G C R i) := by
  have ox : x ∉ fullPart G C R := fun b' => by
    have := (mem_filter.mp b').2
    omega
  constructor
  · intro l ml r mr e
    obtain ⟨ly,lp⟩ := mem_inter.mp ml
    obtain ⟨ry,rp⟩ := mem_inter.mp mr
    obtain ⟨rl,_,xl⟩ := remMem ly
    obtain ⟨rr,_,xr⟩ := remMem ry
    have ci := (mem_filter.mp mi).1
    by_contra f
    exact (partInfo n ci rp).2.2 (h.separateAt (by omega) (nonFull n mx ox)
      rl rr mx ⟨e,f⟩ (G.compl.symm xl) (G.compl.symm xr) ci (partInfo n ci lp).2.2)
  · intro l ml r mr e
    obtain ⟨ly,lp⟩ := mem_sdiff.mp ml
    obtain ⟨ry,rp⟩ := mem_sdiff.mp mr
    by_contra f
    obtain ⟨j',_,k',_,_,a',b',eq⟩ := h.remOff n mx d ly ry ⟨e,f⟩
    rw [eq,mem_insert,mem_singleton] at mi
    rcases mi with rfl|rfl
    · exact lp a'
    · exact rp b'

end FarPair

end A404254Lean.Graph
