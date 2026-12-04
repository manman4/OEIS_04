import A403114Lean.Enumeration
import Mathlib.Data.List.Sort

/-! Restrict exhaustive enumeration to graphs with nondecreasing vertex degrees.
Every labelled graph has a degree-ordered isomorphic copy. This preserves the
maximum cochromatic number and the value obtained using the reference subset DP.
Equal-degree orders are unrestricted; no unique isomorphism representative is claimed. -/
namespace A403114

/-- A finite list of natural-number weights can be made nondecreasing by a permutation. -/
theorem exists_monotone_relabeling {n : ℕ} (weight : Fin n → ℕ) :
    ∃ e : Fin n ≃ Fin n, Monotone (weight ∘ e) := by
  let cmp := fun i j : Fin n => decide (weight i ≤ weight j)
  let xs := (List.finRange n).mergeSort cmp
  have hlen : xs.length = n := by simp [xs]
  have hn : xs.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange n)
  have hc (v : Fin n) : v ∈ xs := by simp [xs]
  have ht (i j k : Fin n) (hij : cmp i j = true) (hjk : cmp j k = true) :
      cmp i k = true := by
    exact decide_eq_true (le_trans (of_decide_eq_true hij) (of_decide_eq_true hjk))
  have htotal (i j : Fin n) : (cmp i j || cmp j i) = true := by
    simpa only [cmp, Bool.or_eq_true, decide_eq_true_eq] using le_total (weight i) (weight j)
  have hs : xs.Pairwise (fun i j => weight i ≤ weight j) :=
    (List.pairwise_mergeSort ht htotal (List.finRange n)).imp (fun h => of_decide_eq_true h)
  have hb : Function.Bijective xs.get := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      exact hn.get_inj_iff.mp hij
    · intro v
      exact List.mem_iff_get.mp (hc v)
  let e : Fin n ≃ Fin n :=
    (finCongr hlen.symm).trans (Equiv.ofBijective xs.get hb)
  refine ⟨e, ?_⟩
  haveI : Std.Refl (fun i j : Fin n => weight i ≤ weight j) := ⟨fun _ => le_rfl⟩
  intro i j hij
  change weight (xs.get (finCongr hlen.symm i)) ≤ weight (xs.get (finCongr hlen.symm j))
  exact hs.rel_get_of_le (by exact hij)

attribute [local instance] Classical.propDecidable

/-- Nondecreasing degrees permit every order within an equal-degree class. -/
def DegreeOrdered {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := by
  classical
  exact Monotone (fun v => G.degree v)

/-- Sort the degrees, relabel the graph, and preserve both isomorphism and its value. -/
theorem exists_degree_ordered_copy {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ H : SimpleGraph (Fin n), DegreeOrdered H ∧ Nonempty (H ≃g G) ∧
      cochromaticNumber H = cochromaticNumber G := by
  classical
  obtain ⟨e, he⟩ := exists_monotone_relabeling (fun v => G.degree v)
  let H := G.comap e.toEmbedding
  let iso : H ≃g G := SimpleGraph.Iso.comap e G
  have hd (v : Fin n) : H.degree v = G.degree (e v) := (iso.degree_eq v).symm
  refine ⟨H, ?_, ⟨iso⟩, ?_⟩
  · change Monotone (fun v => H.degree v)
    intro i j hij
    change H.degree i ≤ H.degree j
    rw [hd i, hd j]
    exact he hij
  · exact cochromaticNumber_equiv e (fun _ _ => Iff.rfl)

/-- Degree-order filtering preserves the maximum over all labelled graphs. -/
theorem a_eq_sup_degree_ordered (n : ℕ) :
    a n = (Finset.univ.filter (fun G : SimpleGraph (Fin n) => DegreeOrdered G)).sup
      cochromaticNumber := by
  classical
  apply Nat.le_antisymm
  · apply a_le_iff.mpr
    intro G
    obtain ⟨H, hH, _, he⟩ := exists_degree_ordered_copy G
    rw [← he]
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH⟩)
  · apply Finset.sup_le
    intro G _
    exact cochromaticNumber_le_a G

/-- The filtered exhaustive search with subset DP computes the original sequence. -/
theorem a_eq_sup_degree_ordered_partitionDP (n : ℕ) :
    a n = (Finset.univ.filter (fun G : SimpleGraph (Fin n) => DegreeOrdered G)).sup
      (fun G => partitionDP n G) := by
  classical
  rw [a_eq_sup_degree_ordered]
  apply Finset.sup_congr rfl
  intro G _
  exact (partitionDP_eq_cochromaticNumber n G (by simp)).symm

end A403114
