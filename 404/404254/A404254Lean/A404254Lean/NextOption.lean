import A404254Lean.PairDegrees

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

def fit (G : Graph) (s : Vertices) (d : ℕ) := G.legal s ∧ G.degreeLE s d

def branch (G : Graph) (s : Vertices) (v x y d : ℕ) :=
  let H := G.nbr s v
  (∀ i ∈ s, (G.nbr (insert x (insert v s)) i).card = d → ¬G.adj y i) ∧
  (G.adj x y → (G.nbr s x).card < d ∧ (G.nbr s y).card < d) ∧
  G.pairOK H (G.nbr H x) (G.nbr H y) (G.adj x y) ∧
  (s.card = H.card ∨ G.allowed s v x y)

theorem branch_iff (a : G.fit (insert x (insert v s)) d)
    (b : G.fit (insert y (insert v s)) d) (hv : v ∉ s)
    (hx : x ∉ insert v s) (hy : y ∉ insert v s) (xy : x ≠ y)
    (e : ¬G.adj x v) (l : ¬G.adj y v) (ad : G.admissible (G.nbr s v)) :
    G.branch s v x y d ↔ G.fit (insert y (insert x (insert v s))) d := by
  have deg := pair_degrees hx hy xy a.2 b.2
  rw [center_nbr_off G s e,center_nbr_off G s l] at deg
  unfold branch
  constructor
  · rintro ⟨m,q,h,r⟩
    have f : G.degreeLE (insert y (insert x (insert v s))) d := by
      refine deg.mpr ⟨?_,q⟩
      intro i hi c
      rcases mem_insert.mp hi with rfl|z
      · exact l
      · exact m i z c
    refine ⟨?_,f⟩
    rw [insert_comm y x]
    rcases r with c|r
    · have eq := eq_of_subset_of_card_le (G.nbr_subset s v) c.le
      have init := initial_base a.1 b.1 hx hy xy e l ad h
      rwa [eq] at init
    · exact (allowed_iff a.1 b.1 hv hx hy xy e l ad h).mpr r
  · rintro ⟨h,f⟩
    obtain ⟨m,q⟩ := deg.mp f
    rw [insert_comm y x] at h
    have sub := G.nbr_subset s v
    have r := pair_necessary h
      (Subset.trans sub (Subset.trans (subset_insert ..)
        (Subset.trans (subset_insert ..) (subset_insert ..))))
      (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..))
      (fun w => hx (mem_insert_of_mem (sub w))) (fun w => hy (mem_insert_of_mem (sub w))) xy
    exact ⟨fun i hi => m i (mem_insert_of_mem hi),q,r,
      .inr ((allowed_iff a.1 b.1 hv hx hy xy e l ad r).mp h)⟩

theorem next_type (G : Graph) (s : Vertices) (x y : ℕ) :
    G.nbr (insert x s) y = if G.adj x y then insert x (G.nbr s y) else G.nbr s y := by
  rw [flip]
  simp [nbr,filter_insert]

end A404254Lean.Graph
