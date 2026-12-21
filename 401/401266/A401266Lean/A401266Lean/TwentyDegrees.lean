import A401266Lean.TwentyEquality

/-! Every low-degree point would have three unused partners, all of degree nine. Their sets of partners must be disjoint. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

def missingPartners (V : Points) (H : Family) (x : ℕ) := V.erase x \ neighbors H V x

namespace System
variable (h : System V H)
include h

theorem twenty_partners (hv : V.card = 20) (ha : alpha V H ≤ 7)
    (hx : x ∈ V) (dx : degree H x ≤ 8) :
    degree H x = 8 ∧ H.card = 57 ∧ (missingPartners V H x).card = 3 ∧
      ∀ z ∈ missingPartners V H x, degree H z = 9 := by
  let W := missingPartners V H x
  have wc : W.card = 20 - 1 - degree H x * 2 := by
    unfold W missingPartners
    rw [h.unused_degree hx,hv]
  obtain ⟨A,sub,c⟩ := exists_subset_card_eq (s:=W) (n:=3) (by omega)
  obtain ⟨e,d,at'⟩ := h.twenty_equality hv ha hx c sub
  obtain ⟨a,b,t,ab,_,_,eq⟩ := card_eq_three.mp c
  have pair : ({a,b} : Points) ⊆ A := by
    rw [eq]
    exact insert_subset (by simp) (singleton_subset_iff.mpr (by simp))
  have we : W = A := by
    apply Subset.antisymm _ sub
    intro z hz
    by_contra nz
    have az : z ≠ a := fun he => nz (he.symm ▸ pair (by simp : a ∈ ({a,b} : Points)))
    have bz : z ≠ b := fun he => nz (he.symm ▸ pair (by simp : b ∈ ({a,b} : Points)))
    have card : ({z,a,b} : Points).card = 3 := card_eq_three.mpr ⟨_,_,_,az,bz,ab,rfl⟩
    have bt := (h.twenty_equality hv ha hx card (insert_subset hz (pair.trans sub))).2.2
    have same := linear_iff_unique_pair.mp h.linear _ (card_eq_two.mpr ⟨_,_,ab,rfl⟩)
      _ bt _ at' (subset_insert _ _) pair
    exact nz (same ▸ (mem_insert_self z ({a,b} : Points)))
  rw [we,c] at wc
  change degree H x = 8 ∧ H.card = 57 ∧ W.card = 3 ∧ ∀ z ∈ W, degree H z = 9
  rw [we]
  exact ⟨by omega,by omega,c,d⟩

theorem twenty_impossible (hv : V.card = 20) (ha : alpha V H ≤ 7) : False := by
  obtain ⟨z,hz,dz⟩ := h.twenty_low hv ha
  have m := (h.twenty_partners hv ha hz dz).2.1
  let L := V.filter (fun x => degree H x ≤ 8)
  have ls : L ⊆ V := filter_subset _ _
  have high (x : ℕ) (hx : x ∈ V \ L) : degree H x = 9 := by
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    have cap := (h.twenty_partner hv hx).1
    have : ¬ degree H x ≤ 8 := fun le => hn (mem_filter.mpr ⟨hx,le⟩)
    omega
  have data (x : ℕ) (hx : x ∈ L) :=
    h.twenty_partners hv ha (ls hx) (mem_filter.mp hx).2
  have lc : L.card = 9 := by
    have total := sum_sdiff ls (f:=degree H)
    rw [sum_const_nat high,sum_const_nat (m:=8) (fun x hx => (data x hx).1),
      h.degree_sum,m,card_sdiff_of_subset ls,hv] at total
    have := card_le_card ls
    omega
  let F := missingPartners V H
  have sub (x : ℕ) (hx : x ∈ L) : F x ⊆ V \ L := by
    intro u hu
    have du := (data _ hx).2.2.2 _ hu
    exact mem_sdiff.mpr ⟨(mem_erase.mp (mem_sdiff.mp hu).1).2,
      fun hm => (by have := (mem_filter.mp hm).2; omega)⟩
  have swap (x : ℕ) (hx : x ∈ L) (u : ℕ) (hu : u ∈ F x) : x ∈ F u := by
    apply (h.unused_iff (mem_sdiff.mp (sub x hx hu)).1).mpr
    rw [pair_comm]
    exact (h.unused_iff (ls hx)).mp hu
  have dis : (L : Set ℕ).PairwiseDisjoint F := by
    intro a ha' b hb ne
    apply disjoint_left.mpr
    intro u au bu
    have uh := sub a ha' au
    have small : (F u).card ≤ 1 := by
      unfold F missingPartners
      rw [h.unused_degree (mem_sdiff.mp uh).1,hv,high u uh]
    exact ne (card_le_one.mp small a (swap a ha' u au) b (swap b hb u bu))
  have bound := card_le_card (show L.biUnion F ⊆ V \ L by
    intro u hu
    obtain ⟨a,ha',hu⟩ := mem_biUnion.mp hu
    exact sub _ ha' hu)
  rw [card_biUnion dis,sum_const_nat (m:=3) (f:=fun x => (F x).card)
    (fun x hx => (data x hx).2.2.1),card_sdiff_of_subset ls,hv,lc] at bound
  omega

end System

theorem eight_le_f_twenty : 8 ≤ f 20 := by
  apply le_f_iff.mpr
  intro V H h hv
  by_contra! hn
  exact h.twenty_impossible hv (by omega)

end A401266Lean
