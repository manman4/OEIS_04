import A404254Lean.FiveRest

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

theorem center_nbr_off (G : Graph) (s : Vertices) (e : ¬G.adj x v) :
    G.nbr (insert v s) x = G.nbr s x := by simp [nbr,filter_insert,e]

theorem center_common_off (G : Graph) (s : Vertices) (e : ¬G.adj x v) (d : ¬G.adj y v) :
    G.nbr (insert v s) x ∩ G.nbr (insert v s) y = G.nbr s x ∩ G.nbr s y := by
  rw [center_nbr_off G s e,center_nbr_off G s d]

theorem independent_center_split (G : Graph) (hv : v ∉ s)
    (e : ¬G.adj x v) (d : ¬G.adj y v) :
    ¬G.compl.hasEdge (insert v s \ (G.nbr (insert v s) x ∪ G.nbr (insert v s) y)) ↔
      ¬G.compl.hasEdge (s \ (G.nbr s x ∪ G.nbr s y)) ∧
      ∀ z ∈ s \ G.nbr s v, G.adj x z ∨ G.adj y z := by
  let w := s \ (G.nbr s x ∪ G.nbr s y)
  have a : insert v s \ (G.nbr s x ∪ G.nbr s y) = insert v w := by
    ext i
    by_cases h : i = v
    · subst i
      simp [nbr,hv]
    · simp [h,w]
  rw [center_nbr_off G s e,center_nbr_off G s d,a,edge_insert_iff,not_or]
  apply and_congr_right
  intro _
  constructor
  · intro b z m
    obtain ⟨i,j⟩ := mem_sdiff.mp m
    by_contra t
    have u : z ∈ w := by simp [w,nbr,i,not_or.mp t]
    have n : v ≠ z := fun eq => hv (eq.symm ▸ i)
    exact b ⟨z,mem_filter.mpr ⟨u,n,fun l => j (mem_filter.mpr ⟨i,l⟩)⟩⟩
  · rintro b ⟨z,m⟩
    obtain ⟨i,j⟩ := mem_filter.mp m
    obtain ⟨p,q⟩ := mem_sdiff.mp i
    have h := b z (mem_sdiff.mpr ⟨p,fun r => j.2 (mem_filter.mp r).2⟩)
    exact q (mem_union.mpr (h.imp (fun r => mem_filter.mpr ⟨p,r⟩)
      (fun r => mem_filter.mpr ⟨p,r⟩)))

theorem full_pair_checks (a : G.legal (insert x (insert v s)))
    (b : G.legal (insert y (insert v s))) (hv : v ∉ s)
    (hx : x ∉ insert v s) (hy : y ∉ insert v s) (xy : x ≠ y)
    (e : ¬G.adj x v) (d : ¬G.adj y v) :
    G.legal (insert x (insert y (insert v s))) ↔
      (G.adj x y → ¬G.tri (G.nbr s x ∩ G.nbr s y)) ∧
      (¬G.adj x y → ¬G.compl.hasEdge (s \ (G.nbr s x ∪ G.nbr s y)) ∧
        ∀ z ∈ s \ G.nbr s v, G.adj x z ∨ G.adj y z) ∧
      (∀ w ⊆ insert v s, w.card = 5 → G.tri (insert x (insert y w))) := by
  rw [legal,pair_clique a.1 b.1,pair_independent a.2.1 b.2.1 hx hy xy,
    pair_hits a.2.2 b.2.2 hx hy xy,center_common_off G s e d,
    independent_center_split G hv e d]

theorem skip_linked (a : G.adj x y) (b : G.adj x z) (c : G.adj y z)
    (m : z ∈ s) : G.tri (insert x (insert y s)) :=
  ⟨x,mem_insert_self ..,y,mem_insert_of_mem (mem_insert_self ..),z,
   mem_insert_of_mem (mem_insert_of_mem m),a,b,c⟩

end A404254Lean.Graph
