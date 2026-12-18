import A403799Lean.BatchGate
import A403799Lean.MatrixSeeds
import A403799Lean.PackingCounts

/-! Edge masks and storage bounds for uncoloured packings, and early
termination of a scan of a sorted exact-cover column. -/
namespace A403799
open Finset
open scoped Classical

theorem compatible_iff_edge_disjoint {n : ℕ} (s t : Finset (Fin n)) :
    Compatible s t ↔ Disjoint (edges s) (edges t) := by
  unfold Compatible
  constructor
  · intro h
    apply disjoint_left.mpr
    intro e hs ht
    have le := card_le_card (subset_inter (mem_powersetCard.mp hs).1 (mem_powersetCard.mp ht).1)
    have := (mem_powersetCard.mp hs).2
    omega
  · intro h
    by_contra! hh
    obtain ⟨e,sub,sz⟩ := exists_subset_card_eq (show 2 ≤ (s ∩ t).card by omega)
    exact disjoint_left.mp h (mem_powersetCard.mpr ⟨sub.trans inter_subset_left,sz⟩)
      (mem_powersetCard.mpr ⟨sub.trans inter_subset_right,sz⟩)

theorem mask_tests (s t : Face) :
    (joinable s t ↔ s ≠ t ∧ Disjoint (edges s) (edges t)) ∧
    (Count.conflict s t ↔ s ≠ t ∧ ¬ Disjoint (edges s) (edges t)) := by
  simp only [joinable,Count.conflict,compatible_iff_edge_disjoint,and_self]

/-- At a fixed point, erasing the point leaves mutually disjoint pairs. -/
theorem incident_capacity (S : Blocks 15) (sz : ∀ s ∈ S, s.card = 3)
    (co : Set.Pairwise (↑S : Set Face) Compatible) (v : Point) :
    (S.filter (v ∈ ·)).card ≤ 7 := by
  let H := S.filter (v ∈ ·)
  let f := fun s : Face => s.erase v
  have dis : Set.PairwiseDisjoint (↑H : Set Face) f := by
    intro s hs t ht ne
    obtain ⟨hs,sv⟩ := mem_filter.mp (show s ∈ H from hs)
    obtain ⟨ht,tv⟩ := mem_filter.mp (show t ∈ H from ht)
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨xv,xs⟩ := mem_erase.mp hx
    have xt := (mem_erase.mp hy).2
    have inS : ({x,v} : Face) ⊆ s := insert_subset xs (singleton_subset_iff.mpr sv)
    have inT : ({x,v} : Face) ⊆ t := insert_subset xt (singleton_subset_iff.mpr tv)
    exact disjoint_left.mp ((compatible_iff_edge_disjoint s t).mp (co hs ht ne))
      (mem_powersetCard.mpr ⟨inS,by simp [xv]⟩) (mem_powersetCard.mpr ⟨inT,by simp [xv]⟩)
  have eq (s : Face) (m : s ∈ H) : (f s).card = 2 := by
    rw [show f s = s.erase v from rfl,card_erase_of_mem (mem_filter.mp m).2,sz s (mem_filter.mp m).1]
  have le := card_le_univ (H.biUnion f)
  rw [card_biUnion dis, sum_congr rfl eq, sum_const, Fintype.card_fin] at le
  change H.card ≤ 7
  simp only [smul_eq_mul] at le
  omega

variable {F : Bundle} {X : Blocks 15}

lemma block_size_three (h : Packing F X) {s} (hs : s ∈ allBlocks F X) : s.card = 3 := by
  rcases mem_union.mp hs with fix | ex
  · obtain ⟨A,ha,hit⟩ := mem_biUnion.mp fix
    exact (h.family.parts A ha).2.2 s hit
  · exact (h.extras s ex).1

lemma packing_linear (h : Packing F X) :
    Set.Pairwise (↑(allBlocks F X) : Set Face) Compatible := by
  intro s hs t ht ne
  rcases mem_union.mp hs with f | e <;> rcases mem_union.mp ht with g | d
  · obtain ⟨A,ha,sa⟩ := mem_biUnion.mp f
    obtain ⟨B,hb,tb⟩ := mem_biUnion.mp g
    by_cases eq : A = B
    · subst B
      obtain ⟨r,eq,_⟩ := axis_labels A (h.family.parts A ha)
      change s ∈ A at sa
      change t ∈ A at tb
      rw [← eq] at sa tb
      obtain ⟨i,_,rfl⟩ := mem_image.mp sa
      obtain ⟨j,_,rfl⟩ := mem_image.mp tb
      have ij : i ≠ j := fun a => ne (a ▸ rfl)
      have dis : Disjoint (line5 r i) (line5 r j) :=
        disjoint_left.mpr (fun _ a b => ij ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2))
      simp [Compatible,disjoint_iff_inter_eq_empty.mp dis]
    · exact h.family.separate ha hb eq s sa t tb
  · simpa only [Compatible,inter_comm] using (h.extras t d).2 s f
  · exact (h.extras s e).2 t g
  · exact h.pairs e d ne

/-- One incident triple from each fixed class is unavailable to the extras. -/
theorem packing_capacity (h : Packing F X) (v : Point) :
    ((allBlocks F X).filter (v ∈ ·)).card ≤ 7 ∧
    (F.card = 3 → (X.filter (v ∈ ·)).card ≤ 4) := by
  have bound := incident_capacity (allBlocks F X) (fun _ hs => block_size_three h hs)
    (packing_linear h) v
  refine ⟨bound,fun ht => ?_⟩
  let atV := fun A : Blocks 15 => A.filter (v ∈ ·)
  have non (A) (ha : A ∈ F) : (atV A).Nonempty := by
    obtain ⟨s,hs,hv⟩ := mem_biUnion.mp
      (show v ∈ A.biUnion id by rw [(h.family.parts A ha).2.1]; simp)
    exact ⟨s,mem_filter.mpr ⟨hs,hv⟩⟩
  have dis : Set.PairwiseDisjoint (↑F : Set (Blocks 15)) atV := by
    intro A ha B hb ne
    apply disjoint_left.mpr
    intro s sa sb
    have co := h.family.separate ha hb ne s (mem_filter.mp sa).1 s (mem_filter.mp sb).1
    simp [Compatible,(h.family.parts A ha).2.2 s (mem_filter.mp sa).1] at co
  have sep : Disjoint (F.biUnion atV) (atV X) := by
    apply disjoint_left.mpr
    intro s hs hx
    obtain ⟨A,ha,sa⟩ := mem_biUnion.mp hs
    have ex := h.extras s (mem_filter.mp hx).1
    have co := ex.2 s (mem_biUnion.mpr ⟨A,ha,(mem_filter.mp sa).1⟩)
    simp [Compatible,ex.1] at co
  have eq : (allBlocks F X).filter (v ∈ ·) = F.biUnion atV ∪ atV X := by
    ext s
    simp [allBlocks,atV,or_and_right,exists_and_right,and_assoc]
  rw [eq,card_union_of_disjoint sep] at bound
  have low := card_le_card_biUnion dis non
  change (atV X).card ≤ 4
  omega

/-- The rows in any column inherit the global nondecreasing defect order.
After a failed bound, no member of a still payable cover occurs in the suffix. -/
theorem paid_sorted_break {K : Finset Stamp} {d u x : ℕ} (paid : Paid K d u x)
    (r : Stamp) (rs : List Stamp)
    (sorted : (r :: rs).Pairwise (fun i j => i.2.1 ≤ j.2.1))
    (cut : d - (K.card - 1) < r.2.1) :
    ∀ i ∈ r :: rs, i ∉ K := by
  intro i hi hk
  have le : r.2.1 ≤ i.2.1 := by
    rcases List.mem_cons.mp hi with rfl|h
    · exact le_rfl
    · exact (List.pairwise_cons.mp sorted).1 i h
  cases paid with
  | done => simp at hk
  | step _ _ guard _ =>
    have := (guard i hk).1
    omega

end A403799
