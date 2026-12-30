import A404254Lean.HeavyBound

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

theorem noThreeLink (n : C.card = 4) (mx : x ∈ R) (sz : (G.nbr C x).card = 3) :
    False := by
  let L' := (G.miss R x).filter fun y => (G.nbr C y).card ≠ 3
  have d : 7 ≤ (G.miss R x).card := by
    have := h.farRestSize
    have := h.restBound mx
    omega
  have s' : 3 ≤ L'.card := by
    have b' := h.heavyBound n mx
    have e := card_filter_add_card_filter_not (s := G.miss R x)
      (fun y => (G.nbr C y).card = 3)
    change _ + L'.card = _ at e
    omega
  obtain ⟨T',sub,c⟩ := exists_subset_card_eq s'
  have t' : T' ⊆ G.miss R x := Subset.trans sub (filter_subset ..)
  have sv := Subset.trans (G.miss_subset R x) h.restSubset
  have ed : G.hasEdge (G.miss R x \ T') := by
    by_contra e
    have a' := alpha_three h.free h.hit (by rw [h.size]; decide) _
      (Subset.trans sdiff_subset sv) (indep_no_edge.mpr e)
    rw [card_sdiff_of_subset t',c] at a'
    omega
  obtain ⟨y',my,z',mz,e⟩ := ed
  obtain ⟨ry,ny⟩ := mem_sdiff.mp my
  obtain ⟨rz,nz⟩ := mem_sdiff.mp mz
  have f := nbr_free (show z' ∈ G.nbr V y' from
    mem_filter.mpr ⟨sv rz,e⟩) (nbr_free (sv ry) h.free)
  have all {i' : ℕ} (mi : i' ∈ T') {j' : ℕ} (mj : j' ∈ G.miss R x) (d' : i' ≠ j') : G.adj i' j' :=
    h.lightUniversal n mx (t' mi) (mem_filter.mp (sub mi)).2 mj d'
  have sub' : T' ⊆ G.nbr (G.nbr V y') z' := by
    intro i' mi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨sv (t' mi),
      G.symm (all mi ry (fun l => ny (l ▸ mi)))⟩,
      G.symm (all mi rz (fun l => nz (l ▸ mi)))⟩
  exact (f T' sub' (fun _ mi _ mj p' => all mi (t' mj) p')).ne c

theorem ruleOutFour (n : C.card = 4) : False := by
  have s' := h.farRestSize
  obtain ⟨T',m,c,a'⟩ := ramsey_fourteen (free_sub h.restSubset h.free) (by omega)
  obtain ⟨x',mx,y',my,z',mz,xy,xz,yz⟩ := independent_three_labels c a'
  have l := h.linkTwo n (m mx) (m my) (m mz) xy xz yz
  have k' := h.linkSmall (m mx)
  have d : (G.nbr C x').card ≠ 2 := h.noTwoLink n (m mx)
  exact h.noThreeLink n (m mx) (by omega)

end FarPair

theorem atMostThreeCommon (n : V.card = 21) (g : G.free V 5) (a' : G.hits V 7) :
    G.commonMissLE V 3 := by
  intro x' mx y' my d off
  let C' := G.miss V x' ∩ G.miss V y'
  have h : G.FarPair V C' (V \ insert x' (insert y' C')) x' y' :=
    ⟨n,g,a',mx,my,⟨d,off⟩,rfl,rfl⟩
  have b' := h.farSize
  have e : C'.card ≠ 4 := h.ruleOutFour
  change C'.card ≤ 3
  omega

end A404254Lean.Graph
