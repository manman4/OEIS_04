import A401266Lean.Cubic

/-! If no independent four-set exists, the distinct closed neighbourhoods
partition the twelve vertices into three cliques of size four. -/

namespace A401266Lean.Graph
open Finset

variable {G : Family} {V : Points} {a b : ℕ}

theorem closed_symm (ha : a ∈ V) (hb : b ∈ closed G V a) :
    a ∈ closed G V b := by
  rcases mem_insert.mp hb with rfl|hm
  · exact mem_insert_self _ _
  obtain ⟨⟨hn,_⟩,he⟩ := mem_adj.mp hm
  apply mem_insert_of_mem
  apply mem_adj.mpr
  exact ⟨⟨hn.symm,ha⟩,by rwa [show ({b,a} : Points) = {a,b} by ext; simp [or_comm]]⟩

theorem three_cliques (hg : G ⊆ V.powersetCard 2) (hv : V.card = 12)
    (hd : ∀ z ∈ V, degree G z = 3)
    (hn : ¬ ∃ W ⊆ V, W.card = 4 ∧ Free G W) :
    ∃ C : Family, C.card = 3 ∧ C.biUnion id = V ∧ (C : Set Points).PairwiseDisjoint id ∧
      ∀ A ∈ C, A.card = 4 ∧ ∀ a ∈ A, closed G V a = A := by
  have sub (x : ℕ) (hx : x ∈ V) : closed G V x ⊆ V :=
    insert_subset hx ((filter_subset _ _).trans (erase_subset _ _))
  have clique {x a b : ℕ} (hx : x ∈ V) (ha : a ∈ closed G V x)
      (hb : b ∈ closed G V x) : b ∈ closed G V a := by
    by_cases ab : a = b
    · subst b; exact mem_insert_self _ _
    by_cases ax : a = x
    · rwa [ax]
    by_cases bx : b = x
    · rw [bx]; exact closed_symm hx ha
    have ha' := sub x hx ha
    have hb' := sub x hx hb
    apply mem_insert_of_mem
    refine mem_adj.mpr ⟨⟨Ne.symm ab,hb'⟩,?_⟩
    by_contra miss
    exact hn (free_four hg hv hd ha' hb' ab
      ((mem_insert.mp (closed_symm hx ha)).resolve_left (Ne.symm ax))
      ((mem_insert.mp (closed_symm hx hb)).resolve_left (Ne.symm bx)) miss)
  have eq {x a : ℕ} (hx : x ∈ V) (ha : a ∈ closed G V x) :
      closed G V a = closed G V x := by
    symm
    apply eq_of_subset_of_card_le (fun _ hb => clique hx ha hb)
    rw [closed_size hg (hd a (sub _ hx ha)),closed_size hg (hd x hx)]
  let C := V.image (closed G V)
  have hu : C.biUnion id = V := by
    ext z
    constructor
    · intro hz
      obtain ⟨A,ha,hz⟩ := mem_biUnion.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact sub x hx hz
    · intro hz
      exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hz,mem_insert_self _ _⟩
  have hc : ∀ A ∈ C, A.card = 4 ∧ ∀ a ∈ A, closed G V a = A := by
    intro A ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact ⟨closed_size hg (hd x hx),fun _ h => eq hx h⟩
  have dis : (C : Set Points).PairwiseDisjoint id := by
    intro A ha B hb hn'
    exact disjoint_left.mpr (fun _ h1 h2 =>
      hn' (((hc _ ha).2 _ h1).symm.trans ((hc _ hb).2 _ h2)))
  refine ⟨C,?_,hu,dis,hc⟩
  have he := card_biUnion dis
  rw [hu,hv,sum_const_nat (m:=4) (f:=fun t => (id t).card) (fun A ha => (hc A ha).1)] at he
  omega

end A401266Lean.Graph
