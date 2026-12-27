import A404152Lean.Cut
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-! Positive supports and elimination of redundant rays. -/
namespace A404152Lean.Cone
open Finset
variable {ι : Type} [Fintype ι] {R S : Rays ι} {x y : Point ι}

def supp (x : Point ι) := univ.filter (fun i => 0 < x i)

@[simp] theorem mem_supp {i : ι} : i ∈ supp x ↔ 0 < x i := by simp [supp]

def Live (R : Rays ι) := ∀ r ∈ R, (supp r).Nonempty

def minimal (R : Rays ι) : Rays ι :=
  {x | x ∈ R ∧ ¬ ∃ y ∈ R, supp y ⊂ supp x}

theorem supp_cross [DecidableEq ι] {L : Row ι} (a : NN x) (b : NN y)
    (p : 0 < L x) (q : L y < 0) : supp (cross L x y) = supp x ∪ supp y := by
  ext i
  rw [mem_union,mem_supp,mem_supp,mem_supp]
  change 0 < L x * y i - L y * x i ↔ _
  constructor
  · intro h
    by_contra k
    have hx : x i = 0 := le_antisymm (le_of_not_gt (fun e => k (Or.inl e))) (a i)
    have hy : y i = 0 := le_antisymm (le_of_not_gt (fun e => k (Or.inr e))) (b i)
    simp [hx,hy] at h
  · rintro (h | h)
    · exact sub_pos.mpr ((mul_neg_of_neg_of_pos q h).trans_le (mul_nonneg p.le (b i)))
    · exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg q.le (a i)).trans_lt (mul_pos p h))

theorem cut_live (r : Regular R) (v : Live R) (L : Row ι) : Live (cut R L) := by
  classical
  rintro z (⟨i,_⟩ | ⟨u,i,w,j,p,q,rfl⟩)
  · exact v _ i
  · rw [supp_cross (r.nonneg _ i) (r.nonneg _ j) p q]
    exact (v u i).mono subset_union_left

/-- Subtract the largest possible multiple, attaining equality on at least one index. -/
theorem subtract_to_face (a : NN x) (b : NN y) (u : (supp y).Nonempty)
    (s : supp y ⊆ supp x) :
    ∃ t : ℚ, 0 < t ∧ NN (x - t • y) ∧ supp (x - t • y) ⊂ supp x := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image (supp y) (fun j => x j / y j) u
  have yi := mem_supp.mp hi
  have xi := mem_supp.mp (s hi)
  let t := x i / y i
  have tp : 0 < t := div_pos xi yi
  refine ⟨t,tp,?_,?_,?_⟩
  · intro j
    change 0 ≤ x j - t * y j
    rcases (b j).eq_or_lt with e | e
    · rw [← e,mul_zero,sub_zero]; exact a j
    · exact sub_nonneg.mpr ((le_div_iff₀ e).mp (hmin _ (mem_supp.mpr e)))
  · intro j hj
    have h := mem_supp.mp hj
    change 0 < x j - t * y j at h
    exact mem_supp.mpr ((mul_nonneg tp.le (b j)).trans_lt (sub_pos.mp h))
  · intro sub
    have h := mem_supp.mp (sub (s hi))
    change 0 < x i - (x i / y i) * y i at h
    rw [div_mul_cancel₀ _ yi.ne',sub_self] at h
    exact h.false

/-- Only generators supported inside the target are needed. -/
theorem Hull.localize (r : Regular R) (h : Hull R x)
    (f : ∀ y ∈ R, supp y ⊆ supp x → Hull S y) : Hull S x := by
  induction h with
  | zero => exact .zero
  | ray i => exact f _ i Subset.rfl
  | @add a b ha hb l m =>
    apply Hull.add
    · apply l
      intro y i sub
      apply f y i
      intro j hj
      exact mem_supp.mpr (add_pos_of_pos_of_nonneg
        (mem_supp.mp (sub hj)) (hb.nn r.nonneg j))
    · apply m
      intro y i sub
      apply f y i
      intro j hj
      exact mem_supp.mpr (add_pos_of_nonneg_of_pos
        (ha.nn r.nonneg j) (mem_supp.mp (sub hj)))
  | @mul t a p _ ih =>
    rcases p.eq_or_lt with e | e
    · rw [← e,zero_smul]; exact .zero
    · apply Hull.mul p
      apply ih
      intro y i sub
      apply f y i
      exact fun _ hj => mem_supp.mpr (mul_pos e (mem_supp.mp (sub hj)))

theorem ray_minimal (r : Regular R) (v : Live R) {x : Point ι} (i : x ∈ R) : Hull (minimal R) x := by
  classical
  by_cases h : ∃ y ∈ R, supp y ⊂ supp x
  · obtain ⟨y,j,s⟩ := h
    obtain ⟨t,p,b,sm⟩ := subtract_to_face (r.nonneg _ i) (r.nonneg _ j) (v _ j) s.1
    have sub := r.subtract (.ray i) (.mul p.le (.ray j)) b
    have yc := card_lt_card s
    have sc := card_lt_card sm
    have hy := ray_minimal r v j
    have hz : Hull (minimal R) (x - t • y) := by
      apply sub.localize r
      intro z k sk
      have lt := (card_le_card sk).trans_lt sc
      exact ray_minimal r v k
    simpa only [sub_add_cancel] using hz.add (.mul p.le hy)
  · exact .ray ⟨i,h⟩
termination_by (supp x).card
decreasing_by all_goals omega

theorem minimal_exact (r : Regular R) (v : Live R) (z : Point ι) :
    Hull (minimal R) z ↔ Hull R z :=
  ⟨fun h => h.bind (fun _ i => .ray i.1),fun h => h.bind (fun _ => ray_minimal r v)⟩

def Covered (R : Rays ι) : Prop := ∀ i, ∃ r ∈ R, 0 < r i

omit [Fintype ι] in
theorem hull_cover (r : Regular R) (h : Hull R x) {i : ι} (p : 0 < x i) :
    ∃ y ∈ R, 0 < y i := by
  by_contra no
  let L : Row ι := LinearMap.proj i
  have zero : ∀ y ∈ R, L y = 0 := fun y j =>
    le_antisymm (le_of_not_gt fun u => no ⟨y,j,u⟩) (r.nonneg y j i)
  exact p.ne' (h.vanish zero)

theorem covered_iff (r : Regular R) : Covered R ↔ ∃ x, Hull R x ∧ Interior x := by
  classical
  constructor
  · intro c
    suffices ∀ s : Finset ι, ∃ x, Hull R x ∧ ∀ i ∈ s, 0 < x i by
      obtain ⟨x,h,p⟩ := this univ
      exact ⟨x,h,fun i => p _ (mem_univ i)⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0,.zero,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨x,h,p⟩ := ih
      obtain ⟨y,j,u⟩ := c i
      refine ⟨x+y,h.add (.ray j),?_⟩
      intro k hk
      rcases mem_insert.mp hk with rfl | m
      · exact add_pos_of_nonneg_of_pos (h.nn r.nonneg _) u
      · exact add_pos_of_pos_of_nonneg (p k m) (r.nonneg _ j k)
  · rintro ⟨x,h,p⟩ i
    exact hull_cover r h (p i)

theorem retained_exact (r : Regular R) (v : Live R) (L : Row ι)
    (e : Rescaled (minimal (cut R L)) S) (z : Point ι) :
    Hull S z ↔ Hull R z ∧ L z = 0 := by
  rw [← rescaled_hull e, minimal_exact (cut_regular r L) (cut_live r v L), cut_exact]

end A404152Lean.Cone
