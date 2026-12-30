import A404254Lean.Basic

/-! Small endpoints. A pair of independent sets gives a triangle-free set,
even when there are arbitrary edges between the two parts. -/
namespace A404254Lean
open Finset Graph
open scoped Classical

variable {G : Graph} {s t : Vertices}

theorem union_bound {u : Vertices} (hs : s ⊆ u) (ht : t ⊆ u)
    (d : Disjoint s t) (i : G.indep s) (j : G.indep t) :
    s.card + t.card ≤ G.b u := by
  rw [← card_union_of_disjoint d]
  exact card_le_b (union_subset hs ht) (no_tri_union i j)

theorem one_more (i : G.indep t) (ht : t ⊆ s) (h : t.card < s.card) :
    t.card + 1 ≤ G.b s := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (s \ t).card by
    rw [card_sdiff_of_subset ht]; omega)
  obtain ⟨ina,out⟩ := mem_sdiff.mp ha
  simpa using union_bound ht (singleton_subset_iff.mpr ina)
    (disjoint_singleton_right.mpr out) i (indep_single G a)

theorem lower_small {n : ℕ} (h : n ≤ 2) : n ≤ F n := by
  apply F_lower_iff.mpr
  intro G s hs _ hits
  have := tri_size (hits s (Subset.refl _) hs)
  omega

theorem lower_five : 3 ≤ F 5 := by
  apply F_lower_iff.mpr
  intro G s hs hf p
  obtain ⟨i,hi,j,hj,n,a⟩ := exists_nonedge hf hs.ge
  have h := one_more (indep_pair a) (show ({i,j} : Vertices) ⊆ s by simp [insert_subset_iff,hi,hj])
    (by simp [n,hs])
  simp [n] at h
  exact (hits_iff.mp p).not_ge h

theorem two_pairs {i j a b : ℕ} (hi : i ∈ s) (hj : j ∈ s) (ha : a ∈ s) (hb : b ∈ s)
    (ij : i ≠ j) (ab : a ≠ b) (ia : i ≠ a) (ib : i ≠ b) (ja : j ≠ a) (jb : j ≠ b)
    (x : ¬G.adj i j) (y : ¬G.adj a b) : 4 ≤ G.b s := by
  have h := union_bound (show ({i,j} : Vertices) ⊆ s by simp [insert_subset_iff,hi,hj])
    (show ({a,b} : Vertices) ⊆ s by simp [insert_subset_iff,ha,hb])
    (by simp [disjoint_left,ia,ib,ja,jb]) (indep_pair x) (indep_pair y)
  simpa [ij,ab] using h

theorem four_obstruction {k : ℕ} (hs : k < s.card) (c : 4 ≤ s.card)
    (hf : G.free s k) (p : G.hits s 4) : False := by
  have ub := hits_iff.mp p
  obtain ⟨i,hi,j,hj,ij,x⟩ := exists_nonedge hf (by omega)
  have extra (v : ℕ) (hv : v ∈ s) : ∃ a ∈ s.erase v, ∃ b ∈ s.erase v, a ≠ b ∧ ¬G.adj a b :=
    exists_nonedge (free_sub (erase_subset v s) hf) (by rw [card_erase_of_mem hv]; omega)
  obtain ⟨a,ha,b,hb,ab,e⟩ := extra i hi
  obtain ⟨ai,ha⟩ := mem_erase.mp ha
  obtain ⟨bi,hb⟩ := mem_erase.mp hb
  have cross (v w : ℕ) (hv : v ∈ s) (hw : w ∈ s) (vw : v ≠ w)
      (h : ¬G.adj v w) (vi : v ≠ i) (wi : w ≠ i) : v = j ∨ w = j := by
    by_contra! r
    exact ub.not_ge (two_pairs hv hw hi hj vw ij vi r.1 wi r.2 h x)
  have hj' : ∃ c ∈ s, c ≠ i ∧ c ≠ j ∧ ¬G.adj j c := by
    rcases cross a b ha hb ab e ai bi with rfl|rfl
    · exact ⟨b,hb,bi,ab.symm,e⟩
    · exact ⟨a,ha,ai,ab,fun f => e (G.symm f)⟩
  obtain ⟨c,hc,ci,cj,jc⟩ := hj'
  obtain ⟨u,hu,v,hv,uv,f⟩ := extra j hj
  obtain ⟨uj,hu⟩ := mem_erase.mp hu
  obtain ⟨vj,hv⟩ := mem_erase.mp hv
  have hi' : ∃ d ∈ s, d ≠ j ∧ d ≠ i ∧ ¬G.adj i d := by
    by_cases ui : u = i
    · subst u; exact ⟨v,hv,vj,uv.symm,f⟩
    by_cases vi : v = i
    · subst v; exact ⟨u,hu,uj,ui,fun q => f (G.symm q)⟩
    exact False.elim ((cross u v hu hv uv f ui vi).elim uj vj)
  obtain ⟨d,hd,dj,di,id'⟩ := hi'
  by_cases cd : c = d
  · subst d
    have h : G.indep {i,j,c} := by
      apply indep_insert (indep_pair jc)
      simp [x,id']
    have e3 := triple_card ij ci.symm cj.symm
    have hh := one_more h (show ({i,j,c} : Vertices) ⊆ s by simp [insert_subset_iff,hi,hj,hc]) (by omega)
    omega
  exact ub.not_ge (two_pairs hj hc hi hd cj.symm di.symm ij.symm dj.symm ci cd jc id')

theorem lower_six : 4 ≤ F 6 := by
  apply F_lower_iff.mpr
  intro G s hs hf p
  exact four_obstruction (by omega) (by omega) hf p

end A404254Lean
