import A404254Lean.Term25.High
import A404254Lean.Term25.Columns

/-! Pruning by degree intervals and independent-set tests. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s t I A B P J : Vertices} {x v k : ℕ}

theorem alpha_step (m : x ∈ s) :
    G.alphaLE s (k+1) ↔ G.alphaLE (s.erase x) (k+1) ∧ G.alphaLE (G.miss s x) k := by
  refine ⟨fun h => ⟨alpha_sub (erase_subset ..) h,miss_alpha h m⟩,?_⟩
  rintro ⟨p,q⟩ U u i
  by_cases e : x ∈ U
  · have l : U.erase x ⊆ G.miss s x := by
      intro j mj
      obtain ⟨d,w⟩ := mem_erase.mp mj
      exact mem_filter.mpr ⟨u w,d,i e w⟩
    have := q _ l (indep_sub (erase_subset ..) i)
    rw [card_erase_of_mem e] at this
    omega
  exact p _ (subset_erase.mpr ⟨u,e⟩) i

theorem degree_window (b : Bad G s) (d : Band G s) (m : v ∈ s) (u : x ∈ G.nbr s v)
    (p : I ⊆ G.nbr s v) (a : A ⊆ G.nbr I x) (q : G.nbr I x ⊆ B) :
    let w := (G.nbr (G.miss s v) x).card
    A.card ≤ min 7 (12-w) ∧ 11-w ≤ B.card + (G.nbr s v \ I).card := by
  obtain ⟨l,h⟩ := forced_bounds p a q
  obtain ⟨_,j,k',z⟩ := row b d m u
  exact ⟨le_min (by omega) (by omega),by omega⟩

theorem final_window (b : Bad G s) (d : Band G s) (n : s.card = 25)
    (a : Unavoidable G s) (m : v ∈ lowSet G s) (u : x ∈ G.nbr s v)
    (e : A ⊆ G.nbr (G.nbr s v) x) (f : B ⊆ G.miss (G.nbr s v) x) :
    let w := (G.nbr (G.miss s v) x).card
    A.card ≤ 12-w ∧ B.card ≤ w-1 := by
  obtain ⟨g,h,_⟩ := row_weight b d n a m u
  have := card_le_card e
  have := card_le_card f
  dsimp only
  omega

theorem forces {y : ℕ} {pos neg : Prop} (h : G.adj x y → pos) (k : ¬G.adj x y → neg) :
    (¬neg → G.adj x y) ∧ (¬pos → ¬G.adj x y) ∧ (pos ∨ neg) :=
  ⟨fun t => Classical.byContradiction (fun i => t (k i)),mt h,(Classical.em _).imp h k⟩

theorem same_group (i : G.indep I) (m : x ∈ I) : G.nbr I x = ∅ :=
  eq_empty_iff_forall_notMem.mpr (fun _ h => i m (mem_filter.mp h).1 (mem_filter.mp h).2)

theorem squeeze (p : P ⊆ I) (m : A ⊆ G.nbr (I \ P) x) (u : G.nbr (I \ P) x ⊆ B) :
    (G.nbr P x).card + A.card ≤ (G.nbr I x).card ∧
    (G.nbr I x).card ≤ (G.nbr P x).card + B.card := by
  rw [← deg_split p]
  exact ⟨Nat.add_le_add_left (card_le_card m) _,Nat.add_le_add_left (card_le_card u) _⟩

theorem at_least_one (a : G.alphaLE s 3) (m : x ∈ s) (u : I ⊆ s)
    (i : G.indep I) (n : I.card = 3) (o : x ∉ I) : (G.nbr I x).Nonempty := by
  by_contra e
  have f := indep_insert (a:=x) i (fun j p t => e ⟨j,mem_filter.mpr ⟨p,t⟩⟩)
  have h := a _ (insert_subset m u) f
  rw [card_insert_of_notMem o,n] at h
  omega

theorem disjoint_test (b : Bad G s) (m : v ∈ s) (j : J ⊆ G.miss s v)
    (n : J.card = 3) (i : G.indep J) (p : P ⊆ G.nbr s v)
    (xmem : x ∈ G.nbr s v) (xout : x ∉ P) (ip : G.indep P)
    (d : ∀ z ∈ P, ¬G.adj x z) : P.card ≤ 2 ∧
    (P.card = 2 → ∀ Q ⊆ G.miss s v, Q.card = 4 → ¬G.tri Q → strikes G (insert x P) Q) := by
  have l := insert_subset xmem p
  have f := indep_insert ip d
  have k := b.no_four_neighbors m j n i _ l f
  rw [card_insert_of_notMem xout] at k
  exact ⟨by omega,fun r _ t c g => b.row_hit m l t f g (by rw [card_insert_of_notMem xout,r,c])⟩

end A404254Lean.Term25
