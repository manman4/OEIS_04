import A404254Lean.Run

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

variable {J : Graph} {f : ℕ → ℕ} {L : List Vertices}

/-- Future vertices are not required to have different current types. -/
def carries (G : Graph) (s t : Vertices) (f : ℕ → ℕ) (L : List Vertices) :=
  ∀ i ∈ t \ s, (G.nbr s i).image f ∈ L

theorem next_carries (r : Relabel G J s f) (b : s ⊆ t) (a : G.fit t d)
    (h : H ⊆ s) (hv : v ∈ s) (closed : G.nbr t v ⊆ s)
    (m : x ∈ t \ s) (c : (t \ s).card = k+1) (l : G.carries s t f L)
    (low : ∀ i ∈ t \ s, (G.nbr H x).card ≤ (G.nbr H i).card)
    {g : ℕ → ℕ} (e : ∀ i ∈ s, g i = f i) (gx : g x = slot (s.image f))
    (q : Relabel G (J.attach (slot (s.image f)) ((G.nbr s x).image f)) (insert x s) g)
    (w : (insert x s).image g = insert (slot (s.image f)) (s.image f)) :
    G.carries (insert x s) t g (J.nextList (s.image f) (H.image f) (f v) d k
      ((G.nbr s x).image f) L) := by
  intro y my
  obtain ⟨j,n⟩ := mem_sdiff.mp my
  have bys : y ∈ t \ s := mem_sdiff.mpr ⟨j,fun i => n (mem_insert_of_mem i)⟩
  have u := insert_subset (mem_sdiff.mp m).1 b
  apply option_iff.mpr
  constructor
  · refine ⟨_,l _ bys,?_⟩
    rw [image_next e gx]
    split <;> simp
  · apply decide_eq_true
    constructor
    · rw [r.transfer_weight h,← image_congr (s:=H) (f:=g) (g:=f) (fun i hi => e i (h hi)),
        q.transfer_weight (Subset.trans h (subset_insert ..))]
      rw [image_congr (s:=H) (f:=g) (g:=f) (fun i hi => e i (h hi)),r.transfer_supply h]
      have budget := inner_budget a.2 b h low bys
      rwa [c,Nat.add_sub_cancel] at budget
    · rw [← w,← e _ hv]
      refine ⟨image_subset_image (G.nbr_subset _ _),?_,
        fit_transfer q n (slot_free _) (fit_sub a (insert_subset j u))⟩
      intro p
      obtain ⟨i,hi,eq⟩ := mem_image.mp p
      obtain ⟨z,adj⟩ := mem_filter.mp hi
      have eq' := q.inj z (mem_insert_of_mem hv) eq
      have yv : G.adj y v := eq' ▸ adj
      exact (mem_sdiff.mp bys).2 (closed (mem_filter.mpr ⟨j,G.symm yv⟩))

theorem run_complete (r : Relabel G J s f) (b : s ⊆ t) (a : G.fit t d)
    (h : H ⊆ s) (hv : v ∈ s) (closed : G.nbr t v ⊆ s)
    (c : (t \ s).card = k) (l : G.carries s t f L) (o : ordered (H.image f) L) :
    run (H.image f) (f v) d k J (s.image f) L := by
  induction k generalizing s J f L with
  | zero => exact r.fit_image (fit_sub a b)
  | succ k ih =>
    have ne' := card_pos.mp (show 0 < (t \ s).card by omega)
    obtain ⟨x,m,p,tail,eq,sub⟩ := first_option ne' l
    cases k with
    | zero =>
      rw [run,eq]
      simp
    | succ k =>
      rw [eq] at o
      obtain ⟨ord,lower⟩ := suffix_order o
      have low : ∀ i ∈ t \ s, (G.nbr H x).card ≤ (G.nbr H i).card := by
        intro i hi
        have q := lower _ (sub i hi)
        rwa [r.transfer_weight h,r.transfer_weight h] at q
      rw [run]
      refine ⟨p,_,tail,eq,?_,?_⟩
      · rw [r.transfer_weight h,r.transfer_supply h,← c]
        exact outer_budget a.2 b h low
      obtain ⟨mx,nx⟩ := mem_sdiff.mp m
      obtain ⟨g,e,gx,q,w⟩ := extend_relabel r nx (slot_free _)
      have u := insert_subset mx b
      have mem := next_carries r b a h hv closed m c sub low e gx q w
      have size : (t \ insert x s).card = k+1 := by
        rw [card_sdiff_of_subset u,card_insert_of_notMem nx]
        rw [card_sdiff_of_subset b] at c
        omega
      have same : H.image g = H.image f := image_congr (fun i hi => e i (h hi))
      have sort := next_ordered (X:=(G.nbr s x).image f) (image_subset_image (f:=f) h)
        ord J (f v) d (k+1)
      have result := ih q u (Subset.trans h (subset_insert ..)) (mem_insert_of_mem hv)
        (Subset.trans closed (subset_insert ..)) size mem (same.symm ▸ sort)
      rwa [same,e v hv,w] at result

end A404254Lean.Graph
