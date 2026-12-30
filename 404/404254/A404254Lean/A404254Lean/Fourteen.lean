import A404254Lean.TriangleCount

/-! Structural constraints on a putative fourteen-point counterexample. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G T : Graph} {s u w : Vertices} {v : ℕ}

theorem triangle_clique (t : G.tri s) :
    ∃ u ⊆ s, u.card = 3 ∧ G.clique u := by
  by_contra e
  exact free_three_iff.mp (free_iff.mpr e) t

theorem fourteen_compl (hf : G.free s 5) (h : G.hits s 6) :
    G.compl.alphaLE s 4 ∧ ∀ u ⊆ s, u.card = 6 →
      ∃ w ⊆ u, w.card = 3 ∧ G.compl.indep w := by
  refine ⟨compl_alpha hf,?_⟩
  intro u hu cu
  obtain ⟨w,hw,cw,c⟩ := triangle_clique (h _ hu cu)
  exact ⟨w,hw,cw,indep_compl_iff.mpr c⟩

theorem complement_cliques_bound (h : G.hits s 6) (hu : u ⊆ s) (hw : w ⊆ s)
    (d : Disjoint u w) (i : G.compl.clique u) (j : G.compl.clique w) :
    u.card + w.card < 6 :=
  lt_of_le_of_lt (union_bound hu hw d (clique_compl_iff.mp i) (clique_compl_iff.mp j))
    (hits_iff.mp h)

theorem fourteen_no_four (hf : G.free s 5) (h : G.hits s 6) (n : 14 ≤ s.card) :
    G.compl.free s 4 := by
  apply free_iff.mpr
  rintro ⟨u,hu,cu,c⟩
  obtain ⟨x,hx,y,hy,xy,e⟩ := exists_nonedge (free_sub (sdiff_subset (s:=s) (t:=u)) hf)
    (by rw [card_sdiff_of_subset hu]; omega)
  have sb : ({x,y} : Vertices) ⊆ s \ u := by simp [insert_subset_iff,hx,hy]
  have z := union_bound (Subset.trans sb sdiff_subset) hu
    (disjoint_of_subset_left sb sdiff_disjoint) (indep_pair e) (clique_compl_iff.mp c)
  simp [xy,cu] at z
  exact (hits_iff.mp h).not_ge (by omega)

theorem intersect_triangles (h : G.hits s 6) (hu : u ⊆ s) (hw : w ⊆ s)
    (i : G.compl.tri u) (j : G.compl.tri w) : ¬Disjoint u w := by
  intro d
  obtain ⟨a,ha,ca,ia⟩ := triangle_clique i
  obtain ⟨b,hb,cb,ib⟩ := triangle_clique j
  have := complement_cliques_bound h (Subset.trans ha hu) (Subset.trans hb hw)
    (Disjoint.mono ha hb d) ia ib
  omega

theorem fourteen_has_triangle (hf : G.free s 5) (n : 14 ≤ s.card) : G.compl.tri s := by
  by_contra q
  have := tri_free_bound_four q (compl_alpha hf)
  omega

theorem thirteen_regular (t : ¬T.tri s) (a : T.alphaLE s 4) (n : s.card = 13)
    (hv : v ∈ s) : (T.nbr s v).card = 4 := by
  have d := a _ (T.nbr_subset s v) (indep_nbr t hv)
  have e := T.card_nbr_add_miss hv
  have b := tri_free_bound_three (G:=T) (s:=T.miss s v)
    (fun z => t (tri_mono (T.miss_subset s v) z)) (miss_alpha a hv)
  omega

theorem common_vertex_regular (hf : G.free s 5) (n : s.card = 14)
    (hv : v ∈ s) (t : ¬G.compl.tri (s.erase v)) :
    ∀ x ∈ s.erase v, (G.compl.nbr (s.erase v) x).card = 4 := by
  intro x hx
  exact thirteen_regular t (alpha_sub (erase_subset ..) (compl_alpha hf))
    (by rw [card_erase_of_mem hv,n]) hx

theorem fourteen_min (hf : G.free s 5) (h : G.hits s 6)
    (n : 14 ≤ s.card) (hv : v ∈ s) : 4 ≤ (G.compl.nbr s v).card := by
  have d := degree_nine hf h hv
  have m := G.card_nbr_add_miss hv
  have eq : G.compl.nbr s v = G.miss s v := by ext; simp [nbr,miss,compl,ne_eq,eq_comm]
  rw [eq]
  omega

theorem outside_triangle (hf : G.free s 5) (h : G.hits s 6)
    (n : s.card = 14) (hv : v ∈ s) (i : G.compl.indep (G.compl.nbr s v)) :
    (G.compl.nbr s v).card = 4 ∧ (G.compl.miss s v).card = 9 ∧
    G.compl.alphaLE (G.compl.miss s v) 3 ∧ G.compl.tri (G.compl.miss s v) ∧
    ∀ x ∈ G.compl.miss s v, ∃ y ∈ G.compl.nbr s v, G.compl.adj x y := by
  have a := compl_alpha hf
  have d := le_antisymm (a _ (nbr_subset ..) i) (fourteen_min hf h n.ge hv)
  have m := G.compl.card_nbr_add_miss hv
  have r := miss_alpha a hv
  refine ⟨d,by omega,r,?_,?_⟩
  · by_contra t
    have := tri_free_bound_three t r
    omega
  intro x hx
  by_contra! z
  have ub := a _ (insert_subset ((mem_filter.mp hx).1) (nbr_subset ..)) (indep_insert i z)
  have out : x ∉ G.compl.nbr s v := fun e => (mem_filter.mp hx).2.2 (mem_filter.mp e).2
  rw [card_insert_of_notMem out,d] at ub
  contradiction

theorem matching_impossible {t : ℕ} (h : 6*t ≤ (13-2*t)*(t-1)) (p : 0 < t)
    (c : 2*t ≤ 13) : False := by
  have : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction

end A404254Lean.Graph
