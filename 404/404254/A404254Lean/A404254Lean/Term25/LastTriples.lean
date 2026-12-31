import A404254Lean.Term25.Triples
import A404254Lean.Term25.Residual

/-! In the last branch every independent four uses the center. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s I : Vertices} {v x y z : ℕ}

theorem final_outside (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25)
    (m : v ∈ lowSet G s) :
    let M := G.miss s v
    M.card = 12 ∧ Family G.compl M ∧ G.hits M 8 ∧ G.hits M 7 := by
  obtain ⟨j,k⟩ := mem_filter.mp m
  have := G.card_nbr_add_miss j
  exact ⟨by omega,(b.family a n j).1,hits_sub (G.miss_subset ..) b.hits,b.outside j⟩

theorem complete_triple (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25)
    (d : Band G s) (f : Unavoidable G s) (m : v ∈ lowSet G s)
    (u : I ⊆ G.nbr s v) (i : G.indep I) (k : I.card = 3) :
    let M := G.miss s v
    RowSet G M I (G.nbr M) ∧ (∀ w ∈ M, ∃ j ∈ I, w ∈ G.nbr M j) ∧
    ∀ j ∈ I, ∀ Q ⊆ M, Q.card = 4 → ¬G.tri Q → ¬G.hasEdge (Q ∩ G.nbr M j) →
      ∃ l ∈ I.erase j, G.hasEdge (Q ∩ G.nbr M l) := by
  have h := (mem_filter.mp m).1
  have w := real_set b a h u i
  refine ⟨w,?_,?_⟩
  · intro t l
    have j : t ∈ s.erase v := mem_erase.mpr ⟨(mem_filter.mp l).2.1,(mem_filter.mp l).1⟩
    obtain ⟨z,r,e⟩ := triple_cover (others d n f m).1 (Subset.trans u (link_sub ..))
      k i j (fun o => disjoint_left.mp (partition G h).2.1 (u o) l)
    exact ⟨z,r,mem_filter.mpr ⟨l,e⟩⟩
  intro j _ Q q c t e
  obtain ⟨l,r,g⟩ := w.2.cover I (Subset.refl _) Q q (by omega) t
  exact ⟨l,mem_erase.mpr ⟨fun eq => e (eq ▸ g),r⟩,g⟩

theorem third_witness (b : Bad G s) (n : s.card = 25) (d : Band G s)
    (f : Unavoidable G s) (m : v ∈ lowSet G s)
    (l : x ∈ G.nbr s v) (r : y ∈ G.nbr s v) (t : z ∈ G.nbr s v)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (i : G.indep {x,y,z}) :
    let M := G.miss s v
    (G.miss M x ∩ G.miss M y).card ≤ 3 := by
  have u := link_sub G s v
  have p : y ∈ G.miss (s.erase v) x :=
    mem_filter.mpr ⟨u r,xy.symm,i (by simp) (by simp)⟩
  have q : z ∈ G.miss (s.erase v) x ∩ G.miss (s.erase v) y :=
    mem_inter.mpr ⟨mem_filter.mpr ⟨u t,xz.symm,i (by simp) (by simp)⟩,
      mem_filter.mpr ⟨u t,yz.symm,i (by simp) (by simp)⟩⟩
  have j : G.miss s v ⊆ s.erase v := fun _ w =>
    mem_erase.mpr ⟨(mem_filter.mp w).2.1,(mem_filter.mp w).1⟩
  exact (miss_pair (others d n f m).1 (u l) p j (free_sub (erase_subset ..) b.free)).2 z q
    (fun w => disjoint_left.mp (partition G (mem_filter.mp m).1).2.1 t w)

end A404254Lean.Term25
