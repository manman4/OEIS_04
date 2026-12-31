import A404254Lean.Term25.Incidence
import A404254Lean.Matching

/-! Degrees 9 to 11 when the non-neighbours contain no independent triple. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s M H I J : Vertices} {v x : ℕ}

theorem Bad.low_start (b : Bad G s) (n : s.card = 25) (m : v ∈ s)
    (l : 9 ≤ (G.nbr s v).card) (u : (G.nbr s v).card ≤ 11) :
    (13 ≤ (G.miss s v).card ∧ (G.miss s v).card ≤ 15) ∧
    ∃ p ⊆ G.nbr s v, p.card = 3 ∧ G.indep p := by
  have := G.card_nbr_add_miss m
  exact ⟨⟨by omega,by omega⟩,ramsey_nine (nbr_free m b.free) l⟩

/-- What the pair loop on the 13-vertex representative tests. -/
def PairScreen (G : Graph) (M : Vertices) :=
  ∀ X ⊆ M, ∀ Y ⊆ M, G.free X 4 → G.free Y 4 →
    (∀ q ⊆ M, q.card = 5 → ¬G.tri q → G.hasEdge (q ∩ X) ∨ G.hasEdge (q ∩ Y)) →
    X ∪ Y = M

theorem Bad.screen_pair (b : Bad G s) (m : v ∈ s) (e : PairScreen G (G.miss s v))
    {y : ℕ} (i : x ∈ G.nbr s v) (j : y ∈ G.nbr s v) (k : x ≠ y) (z : ¬G.adj x y) :
    G.nbr (G.miss s v) x ∪ G.nbr (G.miss s v) y = G.miss s v := by
  have a := G.miss_subset s v
  refine e _ (nbr_subset ..) _ (nbr_subset ..)
    (b.row_free (mem_filter.mp i).1 a) (b.row_free (mem_filter.mp j).1 a) ?_
  intro q hq cq tf
  obtain ⟨w,hw,edge⟩ := b.row_hit m (insert_subset i (singleton_subset_iff.mpr j))
    hq (indep_pair z) tf (by simp [k,cq])
  rw [G.nbr_inter hq w] at edge
  rcases mem_insert.mp hw with rfl|r
  · exact .inl edge
  · rw [mem_singleton.mp r] at edge
    exact .inr edge

theorem Bad.no_sparse_side (b : Bad G s) (n : s.card = 25) (m : v ∈ s)
    (u : (G.nbr s v).card ≤ 11) (na : G.alphaLE (G.miss s v) 2)
    (test : (G.miss s v).card = 13 → PairScreen G (G.miss s v)) : False := by
  let H := G.nbr s v
  let M := G.miss s v
  have hm : M ⊆ s := G.miss_subset s v
  have hn : G.free H 4 := nbr_free m b.free
  have w : H.card + M.card + 1 = 25 := (G.card_nbr_add_miss m).trans n
  have t : M.card < 14 := lt_of_not_ge
    (fun d => alpha_iff.mp na (ramsey_fourteen (free_sub hm b.free) d))
  change H.card ≤ 11 at u
  have cm : M.card = 13 := by omega
  have ch : H.card = 11 := by omega
  have upper : (∑ i ∈ H, (G.nbr M i).card) ≤ H.card * 8 := by
    apply sum_bound
    intro i hi
    by_contra! large
    exact alpha_iff.mp (alpha_sub (G.nbr_subset M i) na)
      (ramsey_nine (b.row_free (mem_filter.mp hi).1 hm) large)
  have below (z) (hz : z ∈ M) : 8 ≤ (G.nbr H z).card := by
    have c : G.clique (H \ G.nbr H z) := by
      intro i hi j hj ij
      obtain ⟨mi,oi⟩ := mem_sdiff.mp hi
      obtain ⟨mj,oj⟩ := mem_sdiff.mp hj
      by_contra no
      have r : z ∈ G.nbr M i ∪ G.nbr M j := by
        rw [b.screen_pair m (test cm) mi mj ij no]; exact hz
      rcases mem_union.mp r with e|e
      · exact oi (mem_filter.mpr ⟨mi,G.symm (mem_filter.mp e).2⟩)
      · exact oj (mem_filter.mpr ⟨mj,G.symm (mem_filter.mp e).2⟩)
    have h := hn _ sdiff_subset c
    rw [card_sdiff_of_subset (G.nbr_subset H z)] at h
    omega
  have aux (S : Vertices) (h : S ⊆ M) : S.card * 8 ≤ ∑ z ∈ S, (G.nbr H z).card := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert z t out ih =>
      obtain ⟨mz,sub⟩ := insert_subset_iff.mp h
      have r := ih sub
      have l := below z mz
      rw [card_insert_of_notMem out,sum_insert out]
      omega
  have lower := aux M (Subset.refl _)
  rw [cm,← cross_sum] at lower
  rw [ch] at upper
  omega

theorem Bad.split_four (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (j : J ⊆ G.miss s v) (n : J.card = 3) (i : G.indep J)
    (u : I ⊆ s) (c : I.card = 4) (k : G.indep I) (o : v ∉ I) :
    ((I ∩ G.miss s v).card = 1 ∧ (I ∩ G.nbr s v).card = 3) ∨
    ((I ∩ G.miss s v).card = 2 ∧ (I ∩ G.nbr s v).card = 2) := by
  have p := b.touch m j n i u c k o
  have lo : 0 < (I ∩ G.miss s v).card := by
    by_contra! e
    exact p (by rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero e)]; simp)
  have hi := a.few_missed m u k c o
  have dj := (partition G m).2.1.mono
    (inter_subset_right (s₁:=I)) (inter_subset_right (s₁:=I))
  have eq : I ∩ G.nbr s v ∪ I ∩ G.miss s v = I := by
    ext z
    simp only [mem_union,mem_inter,nbr,miss,mem_filter]
    have h : z ∈ I → z ∈ s := fun l => u l
    have r : z ∈ I → z ≠ v := fun l e => o (e ▸ l)
    tauto
  have d := card_union_of_disjoint dj
  rw [eq,c] at d
  omega

end A404254Lean.Term25
