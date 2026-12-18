import A403799Lean.Crossings

/-! The loop over unordered pairs of distinct blocks computes paschScore. -/
namespace A403799
open Finset
open scoped Classical
variable {P D : Blocks 15} {t : Lookup15}

/-- The loop may read the endpoints of either block in either order. -/
def Update (P D : Blocks 15) (t : Lookup15) (v : Pt15) (n : ℕ) : Prop :=
  ((¬ ∃ z, ∃ A ∈ D, ∃ B ∈ D, A ≠ B ∧ z ∈ A ∧ z ∈ B) ∧ n = 0) ∨
  ∃ z a b c d, Fork P D z a b c d ∧
    n = bump D v (t a c) (t b d) + bump D v (t a d) (t b c)

lemma skipped_pair (h : ThirdTable P t) (v : Pt15)
    (skip : ¬ ∃ z, ∃ A ∈ D, ∃ B ∈ D, A ≠ B ∧ z ∈ A ∧ z ∈ B) :
    pairHits P D v = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  rintro ⟨A,w⟩ e
  obtain ⟨m,rfl⟩ := mem_filter.mp e
  exact skip (event_data h (mem_increments.mp m)).2.1

theorem update_iff (h : ThirdTable P t) (mem : D ∈ P.powersetCard 2) (v n) :
    Update P D t v n ↔ n = pairHits P D v := by
  constructor
  · rintro (⟨skip,rfl⟩|⟨z,a,b,c,d,f,rfl⟩)
    · exact (skipped_pair h v skip).symm
    · exact (two_updates h f v).symm
  · rintro rfl
    by_cases meet : ∃ z, ∃ A ∈ D, ∃ B ∈ D, A ≠ B ∧ z ∈ A ∧ z ∈ B
    · obtain ⟨z,m⟩ := meet
      obtain ⟨a,b,c,d,f⟩ := fork_exists h mem m
      exact .inr ⟨z,a,b,c,d,f,two_updates h f v⟩
    exact .inl ⟨meet,skipped_pair h v meet⟩

def Scores (P : Blocks 15) (t : Lookup15) (s : Pt15 → ℕ) :=
  ∀ v, ∃ delta : Blocks 15 → ℕ, (∀ D ∈ P.powersetCard 2, Update P D t v (delta D)) ∧
    s v = ∑ D ∈ P.powersetCard 2, delta D

theorem scores_iff (h : ThirdTable P t) (s : Pt15 → ℕ) :
    Scores P t s ↔ s = paschScore P := by
  have total (v : Pt15) : paschScore P v = ∑ D ∈ P.powersetCard 2, pairHits P D v := by
    apply card_eq_sum_card_fiberwise (f := Prod.fst)
    rintro ⟨D,w⟩ e
    exact (event_data h (mem_increments.mp e)).1
  constructor
  · intro run
    funext v
    obtain ⟨δ,ok,eq⟩ := run v
    rw [eq,total]
    exact sum_congr rfl (fun D m => (update_iff h m v _).mp (ok D m))
  · rintro rfl v
    exact ⟨fun D => pairHits P D v,fun D m => (update_iff h m v _).mpr rfl,total v⟩

noncomputable def scoredOrders (P : Blocks 15) (s : Pt15 → ℕ) :=
  ((univ : Finset Lab).filter fun p =>
    firstScores (fun i => s (p.symm i)) ∧ closureOrder (relabel p P)).image
      (fun p => relabel p P)

def ScoredBest (P Q : Blocks 15) (s : Pt15 → ℕ) :=
  Q ∈ scoredOrders P s ∧ ∀ U ∈ scoredOrders P s, stsKey Q ≤ stsKey U

theorem scored_iff {s Q} (h : ThirdTable P t) (run : Scores P t s) :
    ScoredBest P Q s ↔ BestOrder P Q := by
  rw [(scores_iff h s).mp run]
  have eq : scoredOrders P (paschScore P) = admissible P := by
    ext R
    simp only [scoredOrders, admissible, copies, mem_image, mem_filter, mem_univ,
      true_and, order_iff]
    constructor
    · rintro ⟨p,ok,rfl⟩
      exact ⟨⟨p,rfl⟩,ok⟩
    · rintro ⟨⟨p,rfl⟩,ok⟩
      exact ⟨p,ok,rfl⟩
  unfold ScoredBest BestOrder
  rw [eq]

noncomputable def tableCount (P Q : Blocks 15) (s : Pt15 → ℕ) : ℕ :=
  ((univ : Finset Lab).filter fun p =>
    (firstScores (fun i => s (p.symm i)) ∧ closureOrder (relabel p P)) ∧
    stsKey (relabel p P) = stsKey Q).card

/-- For an actual completion, the two updates yield precisely the
score restrictions used by the canonical key and the orbit check. -/
theorem completion_scores {T M} (h : Completed T M) :
    let P := adjoinRoot T M
    ∃ t s Q, ThirdTable P t ∧ Scores P t s ∧ BestOrder P Q ∧
      (∀ r, Scores P t r → r = s) ∧
      tableCount P Q s = (labellings P P).card := by
  obtain ⟨t,ht⟩ := table_exists h
  obtain ⟨Q,hq⟩ := best_exists (third_completion h)
  exact ⟨t,_,Q,ht,(scores_iff ht _).mpr rfl,hq,fun r => (scores_iff ht r).mp,best_count hq⟩

end A403799
