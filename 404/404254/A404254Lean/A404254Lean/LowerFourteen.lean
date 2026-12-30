import A404254Lean.Link
import A404254Lean.Ten

/-! The core is invisible from each vertex outside all triangles.
Applying this twice produces an independent five-set in the complement. -/
namespace A404254Lean
open Finset Graph
open scoped Classical
namespace Graph
variable {G : Graph} {s : Vertices} {a b c v : ℕ}

theorem core_far (hf : G.free s 5) (h : G.hits s 6) (n : s.card = 14)
    (q : G.compl.core s a b c) (hv : v ∈ s) (i : G.compl.indep (G.compl.nbr s v)) :
    ({a,b,c} : Vertices) ⊆ G.compl.miss s v := by
  obtain ⟨ha,hb,hc,ab,ac,bc⟩ := q.labels
  have t := (outside_triangle hf h n hv i).2.2.2.1
  obtain ⟨r,hr,k⟩ := block_of_tri t (miss_subset ..)
  rcases q.2 r k with ⟨u,w⟩|⟨u,w⟩|⟨u,w⟩
  · have e := force_third hf h n hv i k hr u w (ne ab) hc (G.compl.symm ac) (G.compl.symm bc)
    exact insert_subset (hr u) (insert_subset (hr w) (singleton_subset_iff.mpr e))
  · have e := force_third hf h n hv i k hr u w (ne ac) hb (G.compl.symm ab) bc
    exact insert_subset (hr u) (insert_subset e (singleton_subset_iff.mpr (hr w)))
  · have e := force_third hf h n hv i k hr u w (ne bc) ha ab ac
    exact insert_subset e (insert_subset (hr u) (singleton_subset_iff.mpr (hr w)))

theorem link_outside (hf : G.free s 5) (h : G.hits s 6) (n : s.card = 14)
    (q : G.compl.core s a b c) (hv : v ∈ s) (i : G.compl.indep (G.compl.nbr s v))
    {l : ℕ} (hl : l ∈ G.compl.nbr s v) : G.compl.indep (G.compl.nbr s l) := by
  obtain ⟨_,_,_,ab,ac,bc⟩ := q.labels
  have sub := core_far hf h n q hv i
  apply off_support q (nbr_subset _ _ _ hl)
  simp only [support,mem_union,mem_inter,nbr,mem_filter]
  rintro ((⟨⟨_,x⟩,_,y⟩|⟨⟨_,x⟩,_,y⟩)|⟨⟨_,x⟩,_,y⟩)
  · exact link_thin hf h n hv i q.1 sub hl (by simp) (by simp) (ne ab) (G.compl.symm x) (G.compl.symm y)
  · exact link_thin hf h n hv i q.1 sub hl (by simp) (by simp) (ne ac) (G.compl.symm x) (G.compl.symm y)
  · exact link_thin hf h n hv i q.1 sub hl (by simp) (by simp) (ne bc) (G.compl.symm x) (G.compl.symm y)

theorem core_impossible (hf : G.free s 5) (h : G.hits s 6) (n : s.card = 14)
    (q : G.compl.core s a b c) : False := by
  have d := compl_alpha hf
  obtain ⟨v,hv,i⟩ := off_exists q n (fourteen_no_four hf h n.ge) d
  have ha : a ∈ ({a,b,c} : Vertices) := by simp
  have ca := core_far hf h n q hv i ha
  have out : a ∉ G.compl.nbr s v := fun e => (mem_filter.mp ca).2.2 (mem_filter.mp e).2
  have j : G.compl.indep (insert a (G.compl.nbr s v)) := by
    apply indep_insert i
    intro l hl e
    have r := link_outside hf h n q hv i hl
    have f := core_far hf h n q (nbr_subset _ _ _ hl) r ha
    exact (mem_filter.mp f).2.2 (G.compl.symm e)
  have z := d _ (insert_subset (q.1.1 ha) (nbr_subset ..)) j
  rw [card_insert_of_notMem out,(outside_triangle hf h n hv i).1] at z
  contradiction

end Graph

theorem lower_fourteen : 6 ≤ F 14 := by
  apply F_lower_iff.mpr
  intro G s n hf h
  obtain ⟨a,b,c,q⟩ := core_exists hf h n
  exact core_impossible hf h n q

theorem fourteen_to_seventeen (upper : F 17 ≤ 6) {n : ℕ}
    (l : 14 ≤ n) (r : n ≤ 17) : F n = 6 :=
  squeeze lower_fourteen upper l r

end A404254Lean
