import A404254Lean.Term25.LastFit
import A404254Lean.Term25.Avoid

/-! A partial assignment only needs to retain actual pairs. Its lower and
upper sets of forced and possible neighbors may be different. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s H M I R A B : Vertices} {v x z : ℕ}

def Compatible (G : Graph) (M : Vertices) (x y : ℕ) :=
  (G.adj x y → ¬G.tri (G.nbr M x ∩ G.nbr M y)) ∧
  (¬G.adj x y → RowSet G M {x,y} (G.nbr M))

structure Frame (G : Graph) (H M : Vertices) : Prop where
  size : H.card = 12
  outside : M.card = 12
  dis : Disjoint H M
  reg : Family G.compl M
  cap : Cap G.compl M 6
  hits : G.hits M 7
  inside : Inside G H
  live : ∀ x ∈ H, Live G H M (G.nbr M) x
  pair : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → Compatible G M x y
  triangle : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, G.adj x y → G.adj x z → G.adj y z →
    G.indep (G.nbr M x ∩ G.nbr M y ∩ G.nbr M z)
  rows : ∀ x ∈ H, 4 ≤ (G.nbr M x).card ∧ 11 ≤ (G.nbr H x).card + (G.nbr M x).card ∧
    (G.nbr H x).card + (G.nbr M x).card ≤ 12
  cols : ∀ z ∈ M, 12 ≤ used (G.nbr M) H z + (G.nbr M z).card ∧
    used (G.nbr M) H z + (G.nbr M z).card ≤ 13

theorem frame (b : Bad G s) (a : SeesTwo G s) (n : s.card = 25)
    (d : Band G s) (m : v ∈ lowSet G s) :
    Frame G (G.nbr s v) (G.miss s v) := by
  obtain ⟨j,c⟩ := mem_filter.mp m
  obtain ⟨k,r,_,t⟩ := final_outside b a n m
  have p := G.nbr_subset s v
  refine ⟨c,k,(partition G j).2.1,r,(b.family a n j).2 (fun _ h => (d _ h).1),
    t,(b.slice j (Subset.refl _)).1,fun _ h => live_row b a j c h,?_,?_,?_,?_⟩
  · intro x h y l _
    exact ⟨b.pair_free (p h) (p l) (G.miss_subset ..),fun e => real_set b a j
      (insert_subset h (singleton_subset_iff.mpr l)) (indep_pair e)⟩
  · exact fun _ h _ l _ w => b.triangle_common (G.miss_subset ..) (p h) (p l) (p w)
  · intro x h
    obtain ⟨l,g,q,_⟩ := row b d j h
    exact ⟨l,g,q⟩
  intro z h
  rw [used_column G _ _ h]
  exact column d j h

def Step (G : Graph) (H M R : Vertices) (x : ℕ) :=
  Live G H M (G.nbr M) x ∧
  (∀ y ∈ H \ R, Compatible G M x y) ∧
  (∀ z ∈ M, let k := used (G.nbr M) (H \ R) z + (G.nbr M z).card
            k ≤ 13 ∧ 12 ≤ k + R.card ∧
            (k = 13 → ∀ i ∈ R, z ∉ G.nbr M i) ∧
            (k + R.card = 12 → ∀ i ∈ R, z ∈ G.nbr M i)) ∧
  ∀ y ∈ H, ∀ L U : Vertices, L ⊆ G.nbr (H \ R) y → G.nbr (H \ R) y ⊆ U →
    L.card ≤ min 7 (12 - (G.nbr M y).card) ∧
    11 ≤ U.card + R.card + (G.nbr M y).card

theorem Frame.step (w : Frame G H M) (p : R ⊆ H) (h : x ∈ R) : Step G H M R x := by
  refine ⟨w.live x (p h),fun y l => w.pair x (p h) y (mem_sdiff.mp l).1
    (fun e => (mem_sdiff.mp l).2 (e ▸ h)),?_,?_⟩
  · intro z j
    have dj : Disjoint (H \ R) R := sdiff_disjoint
    obtain ⟨lo,hi⟩ := w.cols z j
    have l : 12 - (G.nbr M z).card ≤ used (G.nbr M) ((H \ R) ∪ R) z := by
      rw [sdiff_union_of_subset p]; omega
    have u : used (G.nbr M) ((H \ R) ∪ R) z ≤ 13 - (G.nbr M z).card := by
      rw [sdiff_union_of_subset p]; omega
    obtain ⟨c,e,g,t⟩ := column_rules dj l u
    dsimp only
    exact ⟨by omega,by omega,fun eq => g (by omega),fun eq => t (by omega)⟩
  intro y j L U l u
  obtain ⟨_,lo,hi⟩ := w.rows y j
  have bound := w.inside.bound y j
  obtain ⟨g,t⟩ := forced_bounds (show H \ R ⊆ H from sdiff_subset) l u
  have eq : H \ (H \ R) = R := by
    ext i
    have g : i ∈ R → i ∈ H := fun a => p a
    simp only [mem_sdiff]
    tauto
  rw [eq] at t
  omega

theorem Frame.scan (w : Frame G H M) (p : R ⊆ H) (key : ℕ → ℕ) :
    ∃ xs : List ℕ, xs.length = R.card ∧ Walk key (Step G H M) 0 R xs := by
  obtain ⟨xs,h⟩ := sorted_walk (key:=key) (k:=0)
    (fun _ l _ j _ => w.step (Subset.trans l p) j) (Subset.refl R) (fun _ _ => Nat.zero_le _)
  exact ⟨xs,h.order.2.2.1,h⟩

end A404254Lean.Term25
