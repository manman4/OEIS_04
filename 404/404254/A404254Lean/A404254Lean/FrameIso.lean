import A404254Lean.FrameEdges

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

open A404254Lean.Seventeen
namespace Frame
variable (r : G.Frame s p q a b)
include r

theorem ringReflect (_hi : i ∈ base) (hj : j ∈ base)
    (t : (I.nbr base i).image (icoLabels p q a b) = G.nbr s (icoLabels p q a b i))
    (e : G.adj (icoLabels p q a b i) (icoLabels p q a b j)) : I.adj i j := by
  have n := mem_filter.mpr ⟨r.labelMem hj,e⟩
  change icoLabels p q a b j ∈ G.nbr s (icoLabels p q a b i) at n
  rw [← t] at n
  obtain ⟨w,m,h⟩ := mem_image.mp n
  have eq := r.labelInj (I.nbr_subset base i m) hj h
  subst w
  exact (mem_filter.mp m).2

theorem exactPole :
    (I.nbr base 11).image (icoLabels p q a b) = G.nbr s q := by
  have h : 11 ∈ base := mem_range.mpr (by decide)
  symm
  apply eq_of_subset_of_card_le
  · intro t m
    obtain ⟨l,e⟩ := mem_filter.mp m
    rw [← r.labelAll] at l
    obtain ⟨j,n,rfl⟩ := mem_image.mp l
    have d : j ≠ 11 := by rintro rfl; exact G.loop q e
    apply mem_image_of_mem
    refine mem_filter.mpr ⟨n,I.symm ?_⟩
    by_contra no
    have eq := r.imageRing n (fun k _ a' => r.beforePole d (by rintro rfl; exact no a') a')
    exact no (r.ringReflect n h eq (G.symm e))
  rw [card_image_of_injOn (show Set.InjOn (icoLabels p q a b) ↑(I.nbr base 11) from
    fun _ m _ n => r.labelInj (I.nbr_subset base 11 m) (I.nbr_subset base 11 n)),
    regular_ico 11 h,r.g.regFive r.last]

theorem frameIso : Relabel I G base (icoLabels p q a b) := by
  have pole : ∀ j ∈ base, I.adj 11 j → G.adj q (icoLabels p q a b j) := by
    intro j m e
    have h := mem_image_of_mem (icoLabels p q a b) (show j ∈ I.nbr base 11 from
      mem_filter.mpr ⟨m,e⟩)
    rw [r.exactPole] at h
    exact (mem_filter.mp h).2
  have f : ∀ i ∈ base, ∀ j ∈ base, I.adj i j →
      G.adj (icoLabels p q a b i) (icoLabels p q a b j) := by
    intro i m j n e
    by_cases t' : i = 11
    · subst i; exact pole _ n e
    by_cases v' : j = 11
    · subst j; exact G.symm (pole _ m (I.symm e))
    exact r.beforePole t' v' e
  exact ⟨r.labelInj,fun i m j n => ⟨r.ringReflect m n (r.imageRing m (f _ m)),f _ m _ n⟩⟩

theorem lastSees (m : i ≤ 4) : G.adj q (b i) := by
  let j := 5 + (i+3)%5
  have l : 5 ≤ j := by unfold j; omega
  have t' : j < 10 := by unfold j; omega
  have e : I.adj j 11 := by
    change ico j 11 = true
    simp [ico,bow,show j ≠ 11 by omega,l,t']
  have d := (r.frameIso.edge _ (mem_range.mpr (show j < 12 by omega)) 11
    (mem_range.mpr (by decide))).mpr e
  have hi : (j+2)%5 = i := by unfold j; omega
  have eq : icoLabels p q a b j = b i := by simp [icoLabels,not_lt.mpr l,t',hi]
  rw [eq] at d
  exact G.symm d

end Frame
end A404254Lean.Graph
