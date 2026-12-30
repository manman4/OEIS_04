import A404254Lean.Endpoints

/-! The complements of the 9-cycle and the circulant on 13 vertices
with steps 1 and 5, as in circular. -/
namespace A404254Lean
open Finset Graph
open scoped Classical

def cycle9 : Graph where
  adj i j := i+1=j ∨ j+1=i ∨ i+8=j ∨ j+8=i
  symm := by intros; omega
  loop := by intros; omega

def cycle13 : Graph where
  adj i j := i+1=j ∨ j+1=i ∨ i+12=j ∨ j+12=i ∨
    i+5=j ∨ j+5=i ∨ i+8=j ∨ j+8=i
  symm := by intros; omega
  loop := by intros; omega

theorem min_split {s : Vertices} (h : 0 < s.card) :
    ∃ i ∈ s, ∃ t ⊆ s, t.card + 1 = s.card ∧ ∀ j ∈ t, i < j := by
  let i := s.min' (card_pos.mp h)
  have m : i ∈ s := min'_mem s _
  refine ⟨i,m,s.erase i,erase_subset _ _,card_erase_add_one m,?_⟩
  intro j hj
  exact lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase hj)) (mem_erase.mp hj).1.symm

theorem sorted_five {s : Vertices} (h : 5 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ d ∈ s, ∃ e ∈ s, a < b ∧ b < c ∧ c < d ∧ d < e := by
  obtain ⟨a,ha,u,hu,cu,au⟩ := min_split (s:=s) (by omega)
  obtain ⟨b,hb,v,hv,cv,bv⟩ := min_split (s:=u) (by omega)
  obtain ⟨c,hc,w,hw,cw,cw'⟩ := min_split (s:=v) (by omega)
  obtain ⟨d,hd,t,ht,ct,dt⟩ := min_split (s:=w) (by omega)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < t.card by omega)
  exact ⟨a,ha,b,hu hb,c,hu (hv hc),d,hu (hv (hw hd)),e,hu (hv (hw (ht he))),
    au b hb,bv c hc,cw' d hd,dt e he⟩

theorem nine_free : cycle9.compl.free (range 9) 5 := by
  apply compl_free (k:=4)
  intro s hs i
  by_contra! n
  obtain ⟨a,ha,b,hb,c,hc,d,hd,e,he,ab,bc,cd,de⟩ := sorted_five n
  have h₁ := i ha hb
  have h₂ := i hb hc
  have h₃ := i hc hd
  have h₄ := i hd he
  have h₅ := i he ha
  have := mem_range.mp (hs he)
  simp only [cycle9] at h₁ h₂ h₃ h₄ h₅
  omega

theorem nine_cycle_no_tri : ¬cycle9.tri (range 9) := by
  rintro ⟨i,_,j,_,k,_,x,y,z⟩
  simp only [cycle9] at x y z
  omega

theorem nine_bound : cycle9.compl.b (range 9) ≤ 4 := by
  apply b_le_iff.mpr
  intro s hs h
  by_contra! n
  have small (v : ℕ) (hv : v ∈ s) : (cycle9.miss s v).card ≤ 2 := by
    by_contra! g
    have cl : cycle9.clique (cycle9.miss s v) := by
      intro i hi j hj neq
      by_contra e
      obtain ⟨si,ni,ai⟩ := mem_filter.mp hi
      obtain ⟨sj,nj,aj⟩ := mem_filter.mp hj
      exact h ⟨v,hv,i,si,j,sj,⟨ni.symm,ai⟩,⟨nj.symm,aj⟩,⟨neq,e⟩⟩
    exact nine_cycle_no_tri (tri_mono (Subset.trans (cycle9.miss_subset s v) hs) (clique_tri cl g))
  have next (v : ℕ) (hv : v ∈ s) (lt : v < 8) : v+1 ∈ s := by
    have m := small v hv
    have deg := cycle9.card_nbr_add_miss hv
    by_contra out
    have le : (cycle9.nbr s v).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨si,ai⟩ := mem_filter.mp hi
      obtain ⟨sj,aj⟩ := mem_filter.mp hj
      have ii := mem_range.mp (hs si)
      have jj := mem_range.mp (hs sj)
      have ni : v+1 ≠ i := fun eq => out (eq.symm ▸ si)
      have nj : v+1 ≠ j := fun eq => out (eq.symm ▸ sj)
      simp only [cycle9] at ai aj
      omega
    omega
  obtain ⟨a,ha,u,hu,cu,au⟩ := min_split (s:=s) (by omega)
  have lo : a = 0 := by
    by_contra pos
    have le : (cycle9.nbr s a).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨si,ai⟩ := mem_filter.mp hi
      obtain ⟨sj,aj⟩ := mem_filter.mp hj
      have ii := mem_range.mp (hs si)
      have jj := mem_range.mp (hs sj)
      have iu : i ∈ u := by
        have eq := eq_of_subset_of_card_le (show u ⊆ s.erase a from
          fun k hk => mem_erase.mpr ⟨(au k hk).ne',hu hk⟩) (by have := card_erase_add_one ha; omega)
        rw [eq]; exact mem_erase.mpr ⟨(ne ai).symm,si⟩
      have ju : j ∈ u := by
        have eq := eq_of_subset_of_card_le (show u ⊆ s.erase a from
          fun k hk => mem_erase.mpr ⟨(au k hk).ne',hu hk⟩) (by have := card_erase_add_one ha; omega)
        rw [eq]; exact mem_erase.mpr ⟨(ne aj).symm,sj⟩
      have := au i iu
      have := au j ju
      simp only [cycle9] at ai aj
      omega
    have deg := cycle9.card_nbr_add_miss ha
    have := small a ha
    omega
  subst a
  have h1 := next 0 ha (by decide)
  have h2 := next 1 h1 (by decide)
  have h3 := next 2 h2 (by decide)
  have h4 := next 3 h3 (by decide)
  exact h ⟨0,ha,2,h2,4,h4,by simp [Graph.compl,cycle9],by simp [Graph.compl,cycle9],by simp [Graph.compl,cycle9]⟩

end A404254Lean
