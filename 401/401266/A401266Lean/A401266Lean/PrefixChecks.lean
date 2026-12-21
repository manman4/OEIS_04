import A401266Lean.TenRows

/-! All one-, two- and three-point checks persist on every subset of already selected rows. Only labels on pairs of selected points are needed. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace PrefixChecks
variable {S J I : Points} {R L : ℕ → Family}

def Good (H : Family) (T S : Points) (R L : ℕ → Family) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (R x) (R y)) ∧
  (∀ z ∈ T, ∀ p ∈ L z, p ⊆ S → ∀ q ∈ L z, q ⊆ S → p ≠ q → Disjoint p q) ∧
  ∀ J ⊆ S, 1 ≤ J.card → J.card ≤ 3 → Free H J →
    ∀ I ∈ targets T (restrict H T) (9 - J.card), rowHit R J I ∨ rowHit L I J

theorem restrict_good (g : Good H T S R L) (sub : U ⊆ S) : Good H T U R L :=
  ⟨fun _ hx _ hy => g.1 _ (sub hx) _ (sub hy),
   fun _ hz _ hp sp _ hq sq => g.2.1 _ hz _ hp (sp.trans sub) _ hq (sq.trans sub),
   fun _ sj => g.2.2 _ (sj.trans sub)⟩

theorem necessary (h : System V H) (ha : alpha V H ≤ 8) (st : T ⊆ V) (ss : S ⊆ V \ T)
    (rows : ∀ x ∈ S, R x = row H T x)
    (labels : ∀ z ∈ T, ∀ p ⊆ S, p ∈ L z ↔ p ∈ row H (V \ T) z) :
    Good H T S R L := by
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy ne
    rw [rows _ hx,rows _ hy]
    exact h.rows_disjoint (mem_sdiff.mp (ss hx)).2 ne
  · intro z hz p hp sp q hq sq ne
    exact h.row_matching (fun m => (mem_sdiff.mp m).2 hz) ((labels _ hz _ sp).mp hp)
      ((labels _ hz _ sq).mp hq) ne
  · intro J sj _ small fj I hi
    obtain ⟨si,fi,sz⟩ := mem_targets.mp hi
    have out := sj.trans ss
    rcases h.mixed_required fj ((free_restrict si).mp fi) (out.trans sdiff_subset)
      (si.trans st) (sdiff_disjoint.mono out si) (by omega) with r|l
    · obtain ⟨x,hx,p,hp,sp⟩ := r
      exact .inl ⟨x,hx,p,by rw [rows _ (sj hx)]; exact mem_row.mpr ⟨sp.trans si,(mem_row.mp hp).2⟩,sp⟩
    · obtain ⟨z,hz,p,hp,sp⟩ := l
      exact .inr ⟨z,hz,p,(labels _ (si hz) _ (sp.trans sj)).mpr
        (mem_row.mpr ⟨sp.trans out,(mem_row.mp hp).2⟩),sp⟩

theorem all_orders (h : System V H) (ha : alpha V H ≤ 8) (st : T ⊆ V)
    (order : List ℕ) (cover : order.toFinset = V \ T) (k : ℕ) :
    Good H T (order.take k).toFinset (row H T) (row H (V \ T)) := by
  apply restrict_good (necessary h ha st (Subset.refl _) (fun _ _ => rfl) (fun _ _ _ _ => Iff.rfl))
  rw [← cover]
  exact fun _ hm => List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hm))

end PrefixChecks

end A401266Lean
