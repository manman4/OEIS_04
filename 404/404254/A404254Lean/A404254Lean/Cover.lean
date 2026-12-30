import A404254Lean.Ramsey

/-! Delete a vertex after covering every edge of its neighbourhood. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {s u t : Vertices} {G : Graph} {v : ℕ} {k : ℕ}

theorem nbr_excludes (G : Graph) (s : Vertices) (v : ℕ) : v ∉ G.nbr s v :=
  fun h => G.loop v (mem_filter.mp h).2

theorem nbr_free (hv : v ∈ s) (hf : G.free s (k+1)) : G.free (G.nbr s v) k := by
  intro t ht c
  have notin : v ∉ t := fun h => G.nbr_excludes s v (ht h)
  have cl : G.clique (insert v t) := by
    intro i hi j hj n
    rcases mem_insert.mp hi with rfl|it <;> rcases mem_insert.mp hj with rfl|hj
    · exact absurd rfl n
    · exact (mem_filter.mp (ht hj)).2
    · exact G.symm (mem_filter.mp (ht it)).2
    · exact c it hj n
  have b := hf _ (insert_subset hv (Subset.trans ht (nbr_subset ..))) cl
  rw [card_insert_of_notMem notin] at b
  omega

theorem nbr_small (hv : v ∈ s) (hf : G.free s 4) (h : G.hits s k) :
    ¬G.tri (G.nbr s v) ∧ (G.nbr s v).card < k := by
  have f := free_three_iff.mp (nbr_free hv hf)
  exact ⟨f,lt_of_le_of_lt (card_le_b (nbr_subset ..) f) (hits_iff.mp h)⟩

theorem covered (hv : v ∈ s) (h : G.hits s (k+1)) (sub : u ⊆ s) (out : v ∉ u)
    (i : G.indep (G.nbr u v)) : G.hits u k := by
  intro t ht ct
  have z : v ∉ t := fun h' => out (ht h')
  have l : ∀ x ∈ t, G.adj v x → x ∈ G.nbr u v :=
    fun _ hx e => mem_filter.mpr ⟨ht hx,e⟩
  obtain ⟨a,ha,b,hb,c,hc,x,y,w⟩ := h (insert v t) (insert_subset hv (Subset.trans ht sub))
    (by rw [card_insert_of_notMem z,ct])
  rcases mem_insert.mp ha with rfl|at₁
  · have hb' := (mem_insert.mp hb).resolve_left (ne x).symm
    have hc' := (mem_insert.mp hc).resolve_left (ne y).symm
    exact absurd w (i (l _ hb' x) (l _ hc' y))
  rcases mem_insert.mp hb with rfl|bt₁
  · have hc' := (mem_insert.mp hc).resolve_left (ne w).symm
    exact absurd y (i (l _ at₁ (G.symm x)) (l _ hc' w))
  rcases mem_insert.mp hc with rfl|hc
  · exact absurd x (i (l _ at₁ (G.symm y)) (l _ bt₁ (G.symm w)))
  exact ⟨a,at₁,b,bt₁,c,hc,x,y,w⟩

theorem p4_limit (hf : G.free s 4) (h : G.hits s 4) : s.card ≤ 4 :=
  le_of_not_gt fun e => four_obstruction e e.le hf h

theorem cover_one (f : ¬G.tri t) (b : t.card ≤ 3) : ∃ x : ℕ, G.indep (t.erase x) := by
  by_cases e : t.card = 3
  · obtain ⟨a,ha,b,hb,ab,n⟩ := exists_nonedge (free_three_iff.mpr f) e.ge
    have sub : ({a,b} : Vertices) ⊆ t := by simp [insert_subset_iff,ha,hb]
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (t \ {a,b}).card by
      rw [card_sdiff_of_subset sub]; simp [ab,e])
    obtain ⟨xt,out⟩ := mem_sdiff.mp hx
    have eq : ({a,b} : Vertices) = t.erase x := by
      apply eq_of_subset_of_card_le (subset_erase.mpr ⟨sub,out⟩)
      rw [card_erase_of_mem xt]
      simp [ab,e]
    exact ⟨x,eq ▸ indep_pair n⟩
  by_cases l : t.Nonempty
  · obtain ⟨x,hx⟩ := l
    refine ⟨x,?_⟩
    intro i hi j hj z
    exact ne z (card_le_one.mp (by rw [card_erase_of_mem hx]; omega : (t.erase x).card ≤ 1) i hi j hj)
  simp [not_nonempty_iff_eq_empty.mp l,indep]

theorem remove_low (hf : G.free s 4) (h : G.hits s (k+1)) (hv : v ∈ s)
    (d : (G.nbr s v).card ≤ 3) :
    ∃ t ⊆ s, s.card ≤ t.card + 2 ∧ G.hits t k := by
  obtain ⟨x,i⟩ := cover_one (nbr_small hv hf h).1 d
  let u := (s.erase v).erase x
  have sub : u ⊆ s := Subset.trans (erase_subset ..) (erase_subset ..)
  refine ⟨u,sub,?_,covered hv h sub (fun e => notMem_erase _ _ (mem_erase.mp e).2) ?_⟩
  · have a := card_erase_add_one hv
    unfold u
    by_cases z : x ∈ s.erase v
    · have := card_erase_add_one z; omega
    · rw [erase_eq_of_notMem z]; omega
  · apply indep_sub _ i
    intro y hy
    obtain ⟨yu,e⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp yu).1,mem_filter.mpr ⟨sub yu,e⟩⟩

theorem p5_regular (hf : G.free s 4) (h : G.hits s 5) (b : 7 ≤ s.card) (hv : v ∈ s) :
    (G.nbr s v).card = 4 := by
  have d := (nbr_small hv hf h).2
  by_contra! z
  obtain ⟨t,ht,c,p⟩ := remove_low hf h hv (by omega)
  have := p4_limit (free_sub ht hf) p
  omega

theorem p5_limit (hf : G.free s 4) (h : G.hits s 5) : s.card ≤ 7 := by
  by_contra! b
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < s.card by omega)
  have d := p5_regular hf h b.le hv
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (G.nbr s v).card by omega)
  obtain ⟨xs,e⟩ := mem_filter.mp hx
  have sub := erase_subset x s
  have r := p5_regular (free_sub sub hf) (hits_sub sub h)
    (by rw [card_erase_of_mem xs]; omega) (mem_erase.mpr ⟨ne e,hv⟩)
  have eq : G.nbr (s.erase x) v = (G.nbr s v).erase x := by ext; simp [nbr,and_assoc]
  rw [eq,card_erase_of_mem hx,d] at r
  contradiction


end A404254Lean.Graph
