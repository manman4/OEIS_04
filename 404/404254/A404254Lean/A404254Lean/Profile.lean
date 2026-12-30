import A404254Lean.TwentyOne

/-! Incidences from an independent triple at order 21. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical

variable {G : Graph} {s u : Vertices} {x y z : ℕ}
noncomputable section

def tripleDegree (G : Graph) (x y z i : ℕ) : ℕ :=
  (if G.adj x i then 1 else 0) + (if G.adj y i then 1 else 0) +
    (if G.adj z i then 1 else 0)

def profile (G : Graph) (u : Vertices) (x y z k : ℕ) :=
  (u.filter (fun i => G.tripleDegree x y z i = k)).card

theorem profile_sums (G : Graph) (u : Vertices) (x y z : ℕ) :
    let b := G.profile u x y z
    b 0 + b 1 + b 2 + b 3 = u.card ∧
    b 1 + 2*b 2 + 3*b 3 = (G.nbr u x).card + (G.nbr u y).card + (G.nbr u z).card := by
  dsimp only
  induction u using Finset.induction_on with
  | empty => simp [profile,nbr]
  | @insert v u hv ih =>
    unfold profile nbr at *
    simp only [filter_insert,card_insert_of_notMem hv]
    have out (p : ℕ → Prop) [DecidablePred p] : v ∉ u.filter p :=
      fun h => hv (mem_filter.mp h).1
    by_cases a : G.adj x v <;> by_cases b : G.adj y v <;> by_cases c : G.adj z v <;>
      simp [tripleDegree,a,b,c,card_insert_of_notMem,out] at ih ⊢ <;> omega

theorem pair_spare (b : G.commonMissLE s 2) (hx : x ∈ s) (hy : y ∈ s)
    (hz : z ∈ s) (xy : G.compl.adj x y) (xz : G.compl.adj x z)
    (yz : G.compl.adj y z) : ((G.miss s x ∩ G.miss s y).erase z).card ≤ 1 := by
  have a := b x hx y hy xy.1 xy.2
  have m : z ∈ G.miss s x ∩ G.miss s y := mem_inter.mpr
    ⟨mem_filter.mpr ⟨hz,xz.1.symm,xz.2⟩,mem_filter.mpr ⟨hz,yz.1.symm,yz.2⟩⟩
  rw [card_erase_of_mem m]
  omega

theorem profile_at_21 (n : s.card = 21) (a : G.alphaLE s 3)
    (d : ∀ v ∈ s, (G.nbr s v).card ≤ 11) (b : G.commonMissLE s 2)
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (xy : G.compl.adj x y) (xz : G.compl.adj x z) (yz : G.compl.adj y z) :
    let p := G.profile (s \ {x,y,z}) x y z
    p 0 = 0 ∧ p 0 + p 1 + p 2 + p 3 = 18 ∧
      p 1 + 2*p 2 + 3*p 3 ≤ 33 ∧ 3 + p 3 ≤ p 1 ∧ p 1 ≤ 3 := by
  let W := s \ {x,y,z}
  have sub : ({x,y,z} : Vertices) ⊆ s := by simp [insert_subset_iff,hx,hy,hz]
  have cw : W.card = 18 := by
    unfold W
    rw [card_sdiff_of_subset sub,triple_card xy.1 xz.1 yz.1,n]
  have out {i} (h : i ∈ W) : i ∈ s ∧ i ≠ x ∧ i ≠ y ∧ i ≠ z := by
    simpa [W] using h
  have zero : G.profile W x y z 0 = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨wi,e⟩ := mem_filter.mp hi
    have ii : G.indep {x,y,z} := by
      apply indep_insert (indep_pair yz.2)
      simp [xy.2,xz.2]
    have j : G.indep (insert i {x,y,z}) := by
      apply indep_insert ii
      simp [tripleDegree] at e
      simp [show ¬G.adj i x from fun f => e.1.1 (G.symm f),
            show ¬G.adj i y from fun f => e.1.2 (G.symm f),
            show ¬G.adj i z from fun f => e.2 (G.symm f)]
    have q := a _ (insert_subset (out wi).1 sub) j
    rw [card_insert_of_notMem (mem_sdiff.mp wi).2,triple_card xy.1 xz.1 yz.1] at q
    contradiction
  let A := (G.miss s x ∩ G.miss s y).erase z
  let B := (G.miss s x ∩ G.miss s z).erase y
  let C := (G.miss s y ∩ G.miss s z).erase x
  have one : G.profile W x y z 1 ≤ 3 := by
    have incl : W.filter (fun i => G.tripleDegree x y z i = 1) ⊆ A ∪ B ∪ C := by
      intro i hi
      obtain ⟨wi,e⟩ := mem_filter.mp hi
      obtain ⟨si,ix,iy,iz⟩ := out wi
      simp [A,B,C,miss,si,ix,iy,iz]
      unfold tripleDegree at e
      split_ifs at e <;> first | contradiction | tauto
    have hA : A.card ≤ 1 := pair_spare b hx hy hz xy xz yz
    have hB : B.card ≤ 1 := pair_spare b hx hz hy xz xy (G.compl.symm yz)
    have hC : C.card ≤ 1 := pair_spare b hy hz hx yz (G.compl.symm xy) (G.compl.symm xz)
    have r := card_union_le A B
    have t := card_union_le (A ∪ B) C
    exact (card_le_card incl).trans (by omega)
  have l (i : ℕ) (hi : i ∈ s) : (G.nbr W i).card ≤ 11 :=
    (card_le_card (filter_subset_filter _ (show W ⊆ s from sdiff_subset))).trans (d i hi)
  have dx := l x hx
  have dy := l y hy
  have dz := l z hz
  obtain ⟨sum,deg⟩ := profile_sums G W x y z
  rw [cw] at sum
  change G.profile W x y z 0 = 0 ∧ _
  refine ⟨zero,sum,?_,?_,one⟩
  all_goals change _ ≤ _; unfold W at *; omega

end
end A404254Lean.Graph
