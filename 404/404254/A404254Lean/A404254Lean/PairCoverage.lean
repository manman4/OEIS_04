import A404254Lean.PairTests

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

/-- Only sets using both new vertices need testing. -/
theorem pair_hits (a : G.hits (insert x s) (k+2)) (b : G.hits (insert y s) (k+2))
    (hx : x ∉ s) (hy : y ∉ s) (xy : x ≠ y) :
    G.hits (insert x (insert y s)) (k+2) ↔
    ∀ w ⊆ s, w.card = k → G.tri (insert x (insert y w)) := by
  constructor
  · intro h w hw e
    refine h _ (insert_subset_insert x (insert_subset_insert y hw)) ?_
    rw [card_insert_of_notMem (show x ∉ insert y w by simp [xy,show x ∉ w from fun i => hx (hw i)]),
      card_insert_of_notMem (show y ∉ w from fun i => hy (hw i)),e]
  · intro h w hw e
    by_cases mx : x ∈ w
    · by_cases my : y ∈ w
      · have m : y ∈ w.erase x := mem_erase.mpr ⟨xy.symm,my⟩
        have sub : (w.erase x).erase y ⊆ s := by
          intro j hj
          obtain ⟨q,r⟩ := mem_erase.mp hj
          obtain ⟨p,z⟩ := mem_erase.mp r
          exact (mem_insert.mp ((mem_insert.mp (hw z)).resolve_left p)).resolve_left q
        have c := h _ sub (by rw [card_erase_of_mem m,card_erase_of_mem mx,e]; omega)
        rwa [insert_erase m,insert_erase mx] at c
      · apply a w _ e
        intro i hi
        exact mem_insert.mpr ((mem_insert.mp (hw hi)).imp_right fun j =>
          (mem_insert.mp j).resolve_left fun (q : i = y) => my (q ▸ hi))
    · exact b w (fun i hi => (mem_insert.mp (hw hi)).resolve_left fun q => mx (q ▸ hi)) e

def legal (G : Graph) (s : Vertices) : Prop := G.free s 5 ∧ G.alphaLE s 3 ∧ G.hits s 7

theorem legal_sub (u : t ⊆ s) (a : G.legal s) : G.legal t :=
  ⟨free_sub u a.1,alpha_sub u a.2.1,hits_sub u a.2.2⟩

def pairOK (G : Graph) (s X Y : Vertices) (link : Prop) : Prop :=
  (link → ¬G.tri (X ∩ Y)) ∧ (¬link → ¬G.compl.hasEdge (s \ (X ∪ Y))) ∧
  ∀ w ⊆ s, w.card = 5 → ¬G.tri w → G.indep (w ∩ X) → G.indep (w ∩ Y) →
    link ∧ (w ∩ (X ∩ Y)).Nonempty

theorem nbr_inter (G : Graph) (u : t ⊆ s) (v : ℕ) :
    G.nbr t v = t ∩ G.nbr s v := by
  ext i
  by_cases hi : i ∈ t
  · simp [nbr,hi,u hi]
  · simp [nbr,hi]

theorem pair_legal (a : G.legal (insert x s)) (b : G.legal (insert y s))
    (hx : x ∉ s) (hy : y ∉ s) (xy : x ≠ y) :
    G.legal (insert x (insert y s)) ↔
      G.pairOK s (G.nbr s x) (G.nbr s y) (G.adj x y) := by
  rw [legal,pair_clique a.1 b.1,pair_independent a.2.1 b.2.1 hx hy xy,
    pair_hits a.2.2 b.2.2 hx hy xy,pairOK]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  apply forall_congr'
  intro w
  apply forall_congr'
  intro u
  apply forall_congr'
  intro _
  have e : (w ∩ G.nbr s x) ∩ (w ∩ G.nbr s y) = w ∩ (G.nbr s x ∩ G.nbr s y) := by
    ext i
    simp only [mem_inter]
    tauto
  rw [pair_triangle,G.nbr_inter u x,G.nbr_inter u y,e,indep_no_edge,indep_no_edge]
  tauto

theorem pair_symmetry (G : Graph) (s X Y : Vertices) (l : Prop) :
    G.pairOK s X Y l ↔ G.pairOK s Y X l := by
  unfold pairOK
  rw [inter_comm X Y,union_comm X Y]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h w u c t b a => h w u c t a b,fun h w u c t b a => h w u c t a b⟩)

theorem pair_reject (G : Graph) (s X Y : Vertices) (t : Vertices) (h : t ⊆ s)
    (c : t.card = 5) (a : ¬G.tri t) (b : G.indep (t ∩ X)) (d : G.indep (t ∩ Y))
    (e : ¬(t ∩ (X ∩ Y)).Nonempty) (l : Prop) : ¬G.pairOK s X Y l :=
  fun q => e (q.2.2 _ h c a b d).2

theorem pair_center (a : G.admissible H) (b : G.legal (insert x H))
    (c : G.legal (insert y H)) (hx : x ∉ H) (hy : y ∉ H) (xy : x ≠ y)
    (hv : v ∉ insert x (insert y H)) (e : G.nbr (insert x (insert y H)) v = H) :
    G.legal (insert v (insert x (insert y H))) ↔
      G.pairOK H (G.nbr H x) (G.nbr H y) (G.adj x y) := by
  rw [← pair_legal b c hx hy xy]
  refine ⟨legal_sub (subset_insert ..),fun h => add_center (by rwa [e]) hv ?_ h.1 h.2.1 h.2.2⟩
  rw [e,card_sdiff_of_subset (Subset.trans (subset_insert ..) (subset_insert ..)),
    card_insert_of_notMem (by simp [xy,hx]),card_insert_of_notMem hy]
  omega

theorem pair_necessary (a : G.legal s) (sub : H ⊆ s) (mx : x ∈ s) (my : y ∈ s)
    (hx : x ∉ H) (hy : y ∉ H) (xy : x ≠ y) :
    G.pairOK H (G.nbr H x) (G.nbr H y) (G.adj x y) :=
  (pair_legal (legal_sub (insert_subset mx sub) a)
    (legal_sub (insert_subset my sub) a) hx hy xy).mp
    (legal_sub (insert_subset mx (insert_subset my sub)) a)

end A404254Lean.Graph
