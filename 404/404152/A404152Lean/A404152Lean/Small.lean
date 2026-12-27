import A404152Lean.Scaling

/-! The first three plateaus start at 1, 3 and 6. -/
namespace A404152Lean
open Finset

private theorem good_sets (A : Finset ℤ) :
    Good A ↔ ∀ S ∈ A.powerset, ∀ T ∈ A.powerset, S.Nonempty → T.Nonempty →
      S.sum id = T.sum id → S.card = T.card := by
  simp only [Good,mem_powerset]
  exact ⟨fun g _ s _ t => g s t, fun g _ _ s t => g _ s _ t⟩

theorem good_one (x : ℤ) : Good {x} := by
  rw [good_sets]
  simp

private theorem all_insert (x : ℤ) (A : Finset ℤ) (p : Finset ℤ → Prop) :
    (∀ S ∈ (insert x A).powerset, p S) ↔
    (∀ S ∈ A.powerset, p S) ∧ (∀ S ∈ A.powerset, p (insert x S)) := by
  rw [powerset_insert,forall_mem_union]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

theorem good_pair {x y : ℤ} (xy : x ≠ y) (hx : x ≠ 0) (hy : y ≠ 0) :
    Good {x,y} := by
  rw [good_sets]
  simp only [all_insert]
  simp [xy,hx,hy]

set_option maxHeartbeats 800000 in
theorem good_three {a b c : ℤ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Good {a,b,c} ↔ a+b ≠ 0 ∧ a+c ≠ 0 ∧ b+c ≠ 0 ∧
      a+b ≠ c ∧ a+c ≠ b ∧ b+c ≠ a := by
  rw [good_sets]
  simp only [all_insert]
  simp [ab,ac,bc,ha,hb,hc]
  constructor
  · intro h
    omega
  · intro h
    repeat' apply And.intro
    all_goals omega

theorem h_one : 1 ≤ h 1 := by
  apply le_h.mpr
  intro A e
  obtain ⟨x,rfl⟩ := card_eq_one.mp e
  exact ⟨_,Subset.rfl,rfl,good_one x⟩

theorem h_two : h 2 ≤ 1 := by
  have b : h 2 < 2 := by
    apply witness_bound (A := {0,1}) (by decide)
    rintro ⟨B,s,e,g⟩
    have eq := eq_of_subset_of_card_le s (by rw [e]; decide)
    subst B
    have u := g (S := {1}) (T := {0,1}) (by decide) Subset.rfl
      (by decide) (by decide) (by simp)
    simp at u
  omega

theorem h_three : 2 ≤ h 3 := by
  apply le_h.mpr
  intro A e
  obtain ⟨B,s,b,z⟩ := nonzero_part (m := 2) e
  obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp b
  simp at z
  exact ⟨_,s,b,good_pair xy (Ne.symm z.1) (Ne.symm z.2)⟩

private theorem pick_min {A : Finset ℤ} {m : ℕ} (n : m+1 ≤ A.card) :
    ∃ x ∈ A, ∃ B ⊆ A, m ≤ B.card ∧ ∀ y ∈ B, x < y := by
  have p : A.Nonempty := card_pos.mp (by omega)
  let x := A.min' p
  have hx : x ∈ A := min'_mem _ _
  refine ⟨x,hx,A.erase x,erase_subset _ _,?_,?_⟩
  · rw [card_erase_of_mem hx]; omega
  · intro y hy
    exact lt_of_le_of_ne (min'_le _ y (mem_of_mem_erase hy)) (mem_erase.mp hy).1.symm

theorem positive_triple {a b c : ℤ} (ha : 0 < a) (ab : a < b) (bc : b < c) :
    Good {a,b,c} ↔ a+b ≠ c := by
  rw [good_three ab.ne (by omega) bc.ne (by omega) (by omega) (by omega)]
  omega

theorem forced_negative {a b c x : ℤ} (ha : 0 < a) (ab : a < b)
    (e : a+b = c) (hx : x < 0) (p : ¬ Good {a,b,x}) (q : ¬ Good {b,c,x}) :
    x = -a ∨ x = -b := by
  rw [good_three ab.ne (by omega) (by omega) (by omega) (by omega) (by omega)] at p
  rw [good_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at q
  omega

theorem zero_sum_three {a b c : ℤ} (ha : 0 < a) (ab : a < b) (e : a+b = c) :
    Good {c,-a,-b} := by
  rw [good_three (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  omega

private theorem triple_in {A : Finset ℤ} {a b c : ℤ}
    (u : a ∈ A) (v : b ∈ A) (w : c ∈ A) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) (g : Good {a,b,c}) : Has A 3 := by
  refine ⟨{a,b,c},by simp [insert_subset_iff,u,v,w],by simp [ab,ac,bc],g⟩

theorem four_positive {A : Finset ℤ} (e : 4 ≤ A.card) (p : Positive A) : Has A 3 := by
  obtain ⟨a,ha,B,b,nb,lb⟩ := pick_min (m := 3) e
  obtain ⟨x,hx,C,c,nc,lc⟩ := pick_min (m := 2) nb
  obtain ⟨y,hy,D,d,nd,ld⟩ := pick_min (m := 1) nc
  obtain ⟨z,hz⟩ := card_pos.mp nd
  have ax := lb x hx
  have xy := lc y hy
  have yz := ld z hz
  by_cases t : a+x = y
  · exact triple_in ha (b hx) (b (c (d hz))) ax.ne (by omega) (by omega)
      ((positive_triple (p a ha) ax (by omega)).mpr (by omega))
  · exact triple_in ha (b hx) (b (c hy)) ax.ne (by omega) xy.ne
      ((positive_triple (p a ha) ax xy).mpr t)

theorem five_oriented {A : Finset ℤ} (e : A.card = 5) (z : (0:ℤ) ∉ A)
    (hp : 3 ≤ (A.filter (0 < ·)).card) : Has A 3 := by
  let P := A.filter (0 < ·)
  have ps : P ⊆ A := filter_subset _ _
  have pos : Positive P := fun _ i => (mem_filter.mp i).2
  by_cases many : 4 ≤ P.card
  · exact (four_positive many pos).mono ps
  have ep : P.card = 3 := by change 3 ≤ P.card at hp; omega
  obtain ⟨a,ma,B,sB,nB,lB⟩ := pick_min (m := 2) hp
  obtain ⟨b,mb,C,sC,nC,lC⟩ := pick_min (m := 1) nB
  obtain ⟨c,mc⟩ := card_pos.mp nC
  have pa := pos a ma
  have ab := lB b mb
  have bc := lC c mc
  have ia := ps ma
  have ib := ps (sB mb)
  have ic := ps (sB (sC mc))
  by_contra no
  have sum : a+b = c := by
    by_contra ne
    exact no (triple_in ia ib ic ab.ne (by omega) bc.ne
      ((positive_triple pa ab bc).mpr ne))
  have forced : ∀ x ∈ A \ P, x = -a ∨ x = -b := by
    intro x h
    obtain ⟨mx,hx⟩ := mem_sdiff.mp h
    have ne : x ≠ 0 := fun eq => z (eq ▸ mx)
    have neg : x < 0 := by
      by_contra hh
      exact hx (mem_filter.mpr ⟨mx,by omega⟩)
    exact forced_negative pa ab sum neg
      (fun g => no (triple_in ia ib mx ab.ne (by omega) (by omega) g))
      (fun g => no (triple_in ib ic mx bc.ne (by omega) (by omega) g))
  have eq : A \ P = {-a,-b} := by
    apply eq_of_subset_of_card_le
    · intro x mx; simpa using forced x mx
    · rw [card_sdiff_of_subset ps,e,ep]
      simp [ab.ne]
  have sub : ({-a,-b} : Finset ℤ) ⊆ A := eq ▸ sdiff_subset
  exact no (triple_in ic (sub (by simp)) (sub (by simp)) (by omega)
    (by omega) (by omega) (zero_sum_three pa ab sum))

theorem h_six : 3 ≤ h 6 := by
  apply le_h.mpr
  intro A e
  obtain ⟨B,s,b,z⟩ := nonzero_part (m := 5) e
  obtain ⟨d,hd,hp⟩ := orient (m := 3) z (by omega)
  have ne : d ≠ 0 := by omega
  have nz : (0:ℤ) ∉ scale d B := by
    simp [scale,ne,z]
  exact ((scale_has ne).mp (five_oriented ((scale_card ne B).trans b) nz hp)).mono s

end A404152Lean
