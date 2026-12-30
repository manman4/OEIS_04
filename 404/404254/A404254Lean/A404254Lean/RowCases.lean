import A404254Lean.RowFree

/-! A row of a triangle-free set contains at most four vertices.
An edge rules out each common neighbour in the selected set. -/
namespace A404254Lean.TwentyOne
open Finset Graph

instance thinDec (s : Vertices) : Decidable (thinLink s) := by
  unfold thinLink
  infer_instance

def eligible (s : Vertices) (x : ℕ) : Prop :=
  ∀ i ∈ link s x, ∀ j ∈ link s x, edge i j = false

instance eligibleDec (s : Vertices) (x : ℕ) : Decidable (eligible s x) := by
  unfold eligible
  infer_instance

def allowed (s r : Vertices) := r.filter (eligible s)

set_option maxHeartbeats 4000000 in
theorem row_caps :
    (∀ s ∈ A.powerset, 5 ≤ s.card → ¬thinLink s) ∧
    (∀ s ∈ C.powerset, 5 ≤ s.card → ¬thinLink s) := by
  decide +kernel

theorem no_three {s : Vertices} (t : ¬G.tri s) : thinLink s := by
  intro i hi j hj
  obtain ⟨js,ij⟩ := mem_filter.mp hj
  apply eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨h,jk⟩ := mem_filter.mp hk
  obtain ⟨ks,ik⟩ := mem_filter.mp h
  exact t ⟨i,hi,j,js,k,ks,ij,ik,jk⟩

theorem subset_thin {s u : Vertices} (t : ¬G.tri u) (sub : s ⊆ u) : thinLink s :=
  no_three (fun e => t (tri_mono sub e))

theorem can_add {s u : Vertices} {x : ℕ} (t : ¬G.tri u) (sub : s ⊆ u) (hx : x ∈ u) :
    eligible s x := by
  intro i hi j hj
  obtain ⟨a,e⟩ := mem_filter.mp hi
  obtain ⟨b,f⟩ := mem_filter.mp hj
  exact Bool.eq_false_iff.mpr (fun z => t ⟨x,hx,i,sub a,j,sub b,e,f,z⟩)

theorem only_allowed {s r u : Vertices} (t : ¬G.tri u) (sub : s ⊆ u) :
    u ∩ r ⊆ allowed s r := by
  intro x hx
  obtain ⟨xu,xr⟩ := mem_inter.mp hx
  exact mem_filter.mpr ⟨xr,can_add t sub xu⟩

theorem row_sizes {u : Vertices} (t : ¬G.tri u) :
    (u ∩ A).card ≤ 4 ∧ (u ∩ C).card ≤ 4 := by
  constructor
  · exact le_of_not_gt fun e => row_caps.1 _ (mem_powerset.mpr inter_subset_right) e
      (subset_thin t inter_subset_left)
  · exact le_of_not_gt fun e => row_caps.2 _ (mem_powerset.mpr inter_subset_right) e
      (subset_thin t inter_subset_left)

end A404254Lean.TwentyOne
