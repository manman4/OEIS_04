import A404254Lean.Cover

/-! In a K4-free P6 graph on at least nine vertices, retaining an
independent part of a neighbourhood and all non-neighbours gives P5.
Equality at seven vertices is impossible by regularity. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical

variable {G : Graph} {s u : Vertices} {v : ℕ}

theorem keep_independent (hf : G.free s 4) (h : G.hits s 6) (hv : v ∈ s)
    (sub : u ⊆ G.nbr s v) (i : G.indep u) :
    G.hits (G.miss s v ∪ u) 5 ∧ (G.miss s v).card + u.card ≤ 7 := by
  have m := miss_subset G s v
  have j := Subset.trans sub (nbr_subset ..)
  have un := union_subset m j
  have hit : G.hits (G.miss s v ∪ u) 5 := by
    apply covered hv h un
    · intro e
      exact (mem_union.mp e).elim (fun z => (mem_filter.mp z).2.1 rfl)
        (fun z => nbr_excludes G s v (sub z))
    apply indep_sub _ i
    intro a ha
    obtain ⟨ha,e⟩ := mem_filter.mp ha
    exact (mem_union.mp ha).resolve_left fun z => (mem_filter.mp z).2.2 e
  have dis : Disjoint (G.miss s v) u :=
    disjoint_left.mpr fun _ a b => (mem_filter.mp a).2.2 (mem_filter.mp (sub b)).2
  exact ⟨hit,by rw [← card_union_of_disjoint dis]; exact p5_limit (free_sub un hf) hit⟩

theorem no_small_cover (hf : G.free s 4) (h : G.hits s 6) (hv : v ∈ s)
    (n : 9 ≤ s.card) (sub : u ⊆ G.nbr s v) (i : G.indep u) :
    (G.miss s v).card + u.card ≤ 6 := by
  obtain ⟨p,b⟩ := keep_independent hf h hv sub i
  by_contra! z
  let W := G.miss s v ∪ u
  have sw : W ⊆ s := union_subset (miss_subset ..) (Subset.trans sub (nbr_subset ..))
  have cw : W.card = 7 := by
    have dis : Disjoint (G.miss s v) u :=
      disjoint_left.mpr fun _ a b' => (mem_filter.mp a).2.2 (mem_filter.mp (sub b')).2
    unfold W
    rw [card_union_of_disjoint dis]; omega
  have d := card_nbr_add_miss G hv
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (G.nbr s v \ u).card by
    rw [card_sdiff_of_subset sub]; omega)
  obtain ⟨xn,xu⟩ := mem_sdiff.mp hx
  obtain ⟨xs,vx⟩ := mem_filter.mp xn
  have vo : v ∉ W := fun e => (mem_union.mp e).elim
    (fun r => (mem_filter.mp r).2.1 rfl) (fun r => nbr_excludes G s v (sub r))
  have xo : x ∉ W := fun e => (mem_union.mp e).elim (fun r => (mem_filter.mp r).2.2 vx) xu
  have j : G.indep (insert x u) := by
    apply indep_insert i
    intro y hy xy
    have wy : y ∈ W := mem_union_right _ hy
    have deg := p5_regular (free_sub sw hf) p cw.ge wy
    have lim := (nbr_small (sw wy) hf h).2
    have loss : insert v (insert x (G.nbr W y)) ⊆ G.nbr s y :=
      insert_subset (mem_filter.mpr ⟨hv,G.symm (mem_filter.mp (sub hy)).2⟩)
        (insert_subset (mem_filter.mpr ⟨xs,G.symm xy⟩) (filter_subset_filter _ sw))
    have r := card_le_card loss
    have ex : x ∉ G.nbr W y := fun a => xo ((nbr_subset ..) a)
    have ev : v ∉ insert x (G.nbr W y) := by
      intro a
      exact (mem_insert.mp a).elim (ne vx) (fun b' => vo ((nbr_subset ..) b'))
    rw [card_insert_of_notMem ev,card_insert_of_notMem ex,deg] at r
    omega
  have e := (keep_independent hf h hv (insert_subset xn sub) j).2
  rw [card_insert_of_notMem xu] at e
  omega

theorem p6_min (hf : G.free s 4) (h : G.hits s 6) (n : 9 ≤ s.card) (hv : v ∈ s) :
    4 ≤ (G.nbr s v).card := by
  have d := card_nbr_add_miss G hv
  have r := no_small_cover hf h hv n (empty_subset _) (by simp [indep])
  rw [card_empty] at r
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (G.nbr s v).card by omega)
  have b := no_small_cover hf h hv n (singleton_subset_iff.mpr hx) (indep_single G x)
  rw [card_singleton] at b
  obtain ⟨a,ha,c,hc,ac,z⟩ := exists_nonedge (nbr_free hv hf) (by omega)
  have e := no_small_cover hf h hv n
    (show ({a,c} : Vertices) ⊆ G.nbr s v by simp [insert_subset_iff,ha,hc]) (indep_pair z)
  simp [ac] at e
  omega

theorem p6_ten (hf : G.free s 4) (h : G.hits s 6) (n : 10 ≤ s.card) (hv : v ∈ s) :
    (G.nbr s v).card = 5 ∧ G.alphaLE (G.nbr s v) 2 := by
  have d := card_nbr_add_miss G hv
  have m := p6_min hf h (by omega) hv
  have l := (nbr_small hv hf h).2
  obtain ⟨a,ha,c,hc,ac,z⟩ := exists_nonedge (nbr_free hv hf) (by omega)
  have e := no_small_cover hf h hv (by omega)
    (show ({a,c} : Vertices) ⊆ G.nbr s v by simp [insert_subset_iff,ha,hc]) (indep_pair z)
  simp [ac] at e
  refine ⟨by omega,?_⟩
  intro u hu i
  have := no_small_cover hf h hv (by omega) hu i
  omega

theorem five_regular (t : ¬G.tri s) (a : G.alphaLE s 2) (n : s.card = 5)
    (hv : v ∈ s) : (G.nbr s v).card = 2 := by
  have d := card_nbr_add_miss G hv
  have b := a _ (nbr_subset ..) (indep_nbr t hv)
  have c := miss_alpha a hv
  have l : (G.miss s v).card < 3 := by
    by_contra! z
    obtain ⟨i,hi,j,hj,ij,e⟩ := exists_nonedge (free_sub (miss_subset ..) (free_three_iff.mpr t)) z
    have := c _ (show ({i,j} : Vertices) ⊆ G.miss s v by simp [insert_subset_iff,hi,hj]) (indep_pair e)
    simp [ij] at this
  omega

end A404254Lean.Graph
