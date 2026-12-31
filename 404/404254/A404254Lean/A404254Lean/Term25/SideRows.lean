import A404254Lean.Term25.Support
import A404254Lean.Term25.Split
import A404254Lean.Term25.Labels

/-! Reconstruction at a minimum or maximum degree center in a 14-point
neighborhood with independence number at most three. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {H A B R : Vertices} {v x lo hi : ℕ}

def Between (G : Graph) (H : Vertices) (lo hi : ℕ) :=
  ∀ x ∈ H, lo ≤ (G.nbr H x).card ∧ (G.nbr H x).card ≤ hi

theorem centers (h : Inside G H) (i : G.alphaLE H 3) (n : H.card = 14) :
    (∃ v ∈ H, Between G H 5 (G.nbr H v).card) ∧
    (∃ v ∈ H, Between G H (G.nbr H v).card 7) := by
  have ne' := card_pos.mp (show 0 < H.card by omega)
  obtain ⟨u,m,l⟩ := exists_max_image H (fun z => (G.nbr H z).card) ne'
  obtain ⟨w,p,q⟩ := exists_min_image H (fun z => (G.nbr H z).card) ne'
  exact ⟨⟨u,m,fun x j => ⟨(h.sides i n j).2.2.1.1,l x j⟩⟩,
    ⟨w,p,fun x j => ⟨q x j,h.bound x j⟩⟩⟩

/-- The two permutations act on different axes. Their ranges need not be
disjoint, as long as the two side indices are kept separate. -/
theorem between_sides {F T : Graph} {f g : ℕ → ℕ}
    (l : Relabel G F A f) (r : Relabel G.compl T B g) :
    ∃ rows : ℕ → Vertices,
      (∀ j ∈ B, rows (g j) ⊆ A.image f ∧
        ∀ i ∈ A, f i ∈ rows (g j) ↔ G.adj i j) ∧
      (∀ i ∈ B, ∀ j ∈ B, T.compl.adj (g i) (g j) ↔ G.adj i j) := by
  let rows := fun y => A.image f |>.filter fun z =>
    ∃ i ∈ A, ∃ j ∈ B, f i = z ∧ g j = y ∧ G.adj i j
  refine ⟨rows,?_,?_⟩
  · intro j h
    refine ⟨filter_subset ..,?_⟩
    intro i m
    constructor
    · intro a
      obtain ⟨_,p,u,q,t,e,w,d⟩ := mem_filter.mp a
      exact l.inj u m e ▸ r.inj t h w ▸ d
    exact fun d => mem_filter.mpr ⟨mem_image_of_mem f m,i,m,j,h,rfl,rfl,d⟩
  intro i a j b
  rw [(comp_move r).edge i a j b]
  change (i ≠ j ∧ ¬(i ≠ j ∧ ¬G.adj i j)) ↔ G.adj i j
  exact ⟨fun h => Classical.byContradiction (fun e => h.2 ⟨h.1,e⟩),
    fun e => ⟨ne e,fun h => h.2 e⟩⟩

def BudgetOK (G : Graph) (A B R : Vertices) (lo hi : ℕ) :=
  ∀ z ∈ A, let now := 1 + (G.nbr A z).card + used (G.nbr A) (B \ R) z
           now ≤ hi ∧ lo ≤ now + R.card ∧
           (now = hi → ∀ j ∈ R, ¬G.adj j z) ∧
           (now + R.card = lo → ∀ j ∈ R, G.adj j z)

theorem side_budget (m : v ∈ H) (d : Between G H lo hi) (p : R ⊆ G.miss H v) :
    BudgetOK G (G.nbr H v) (G.miss H v) R lo hi := by
  intro z j
  have dj : Disjoint (G.miss H v \ R) R := sdiff_disjoint
  have eq := used_add dj (G.nbr (G.nbr H v)) z
  rw [sdiff_union_of_subset p,used_column G _ _ j] at eq
  obtain ⟨l,h⟩ := d z (mem_filter.mp j).1
  have deg := degree_cut m G z
  rw [if_pos (G.symm (mem_filter.mp j).2)] at deg
  have bound : used (G.nbr (G.nbr H v)) R z ≤ R.card := card_filter_le ..
  refine ⟨by omega,by omega,?_,?_⟩
  · intro hit i t e
    have pos : 0 < used (G.nbr (G.nbr H v)) R z :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨t,mem_filter.mpr ⟨j,e⟩⟩⟩
    omega
  intro hit i t
  have same := eq_of_subset_of_card_le (filter_subset (fun y => z ∈ G.nbr (G.nbr H v) y) R)
    (show R.card ≤ used (G.nbr (G.nbr H v)) R z by omega)
  rw [← same] at t
  exact (mem_filter.mp (mem_filter.mp t).2).2

end A404254Lean.Term25
