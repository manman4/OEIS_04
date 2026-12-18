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

theorem extraPool_by_edges (A : Bundle) (s : Face) :
    s ∈ extraPool A ↔ s.card = 3 ∧ ∀ t ∈ A.biUnion id, Disjoint (edges s) (edges t) := by
  simp [extraPool,mem_powersetCard,compatible_iff_edge_disjoint]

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
  simp only [nsmul_eq_mul,Nat.cast_id] at le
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
    simp [allBlocks,atV,or_and_right]
    grind
  rw [eq,card_union_of_disjoint sep] at bound
  have low := card_le_card_biUnion dis non
  change (atV X).card ≤ 4
  omega

/-- Two internal triples use the whole five-set and specify a unique centre. -/
lemma five_union (h : Packing F X) {s : Face} (hs : s.card = 5)
    {p q} (hp : p ∈ withinFive (allBlocks F X) s)
    (hq : q ∈ withinFive (allBlocks F X) s) (ne : p ≠ q) :
    p ∪ q = s ∧ (p ∩ q).card = 1 := by
  obtain ⟨a,sa⟩ := mem_filter.mp hp
  obtain ⟨b,sb⟩ := mem_filter.mp hq
  have co := packing_linear h a b ne
  unfold Compatible at co
  have eq := card_union_add_card_inter p q
  rw [block_size_three h a,block_size_three h b] at eq
  have sub := union_subset sa sb
  have := card_le_card sub
  exact ⟨eq_of_subset_of_card_le sub (by omega),by omega⟩

lemma within_five_le_two (h : Packing F X) {s : Face} (hs : s.card = 5) :
    (withinFive (allBlocks F X) s).card ≤ 2 := by
  let W := withinFive (allBlocks F X) s
  by_cases one : W.card ≤ 1
  · exact one.trans (by decide)
  rw [card_le_one] at one
  push Not at one
  obtain ⟨p,hp,q,hq,ne⟩ := one
  have eq := (five_union h hs hp hq ne).1
  have sub : W ⊆ {p,q} := by
    intro r hr
    by_contra nr
    simp at nr
    obtain ⟨a,b⟩ := mem_filter.mp hr
    have l := packing_linear h a (mem_filter.mp hp).1 nr.1
    have m := packing_linear h a (mem_filter.mp hq).1 nr.2
    unfold Compatible at l m
    have cover : r ⊆ (r ∩ p) ∪ (r ∩ q) := by
      intro i hi
      have := b hi
      rw [← eq] at this
      simp only [mem_union,mem_inter] at this ⊢
      tauto
    have bound := (card_le_card cover).trans (card_union_le _ _)
    rw [block_size_three h a] at bound
    omega
  exact (card_le_card sub).trans (by simp [ne])

/-- The three bowtie loops partition the unordered pairs by the number
of fixed triples. A mixed entry uses an extra triple and its unique
complement. Counting even fixed triples in this second loop is safe. -/
theorem batch_capacity (h : Packing F X) {s : Face} (hs : s.card = 5) :
    let W := withinFive (allBlocks F X) s
    (W.powersetCard 2).card +
      (W.filter (fun p => s \ p ∈ unusedEdges (allBlocks F X))).card ≤ 1 := by
  intro W
  let M := W.filter (fun p => s \ p ∈ unusedEdges (allBlocks F X))
  have le : W.card ≤ 2 := within_five_le_two h hs
  have sub : M ⊆ W := filter_subset _ _
  have bd := card_le_card sub
  change (W.powersetCard 2).card + M.card ≤ 1
  rw [card_powersetCard]
  rcases eq_empty_or_nonempty M with empty|⟨p,hp⟩
  · rw [empty,card_empty]
    have cases : W.card = 0 ∨ W.card = 1 ∨ W.card = 2 := by omega
    rcases cases with e|e|e <;> rw [e] <;> decide
  obtain ⟨wp,ep⟩ := mem_filter.mp hp
  have one : W ⊆ {p} := by
    intro q wq
    rw [mem_singleton]
    by_contra ne
    have eq := (five_union h hs wp wq (Ne.symm ne)).1
    have inc : s \ p ⊆ q := by
      intro x hx
      obtain ⟨xs,xp⟩ := mem_sdiff.mp hx
      rw [← eq] at xs
      exact (mem_union.mp xs).resolve_left xp
    have sz := (mem_powersetCard.mp (mem_sdiff.mp ep).1).2
    exact (mem_sdiff.mp ep).2 (mem_biUnion.mpr
      ⟨q,(mem_filter.mp wq).1,mem_powersetCard.mpr ⟨inc,sz⟩⟩)
  have small := card_le_card one
  rw [card_singleton] at small
  rw [Nat.choose_eq_zero_of_lt (show W.card < 2 by omega)]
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

/-- Both scans filter the same sorted row list by column, then skip the
already examined prefix. Ties in the other sort fields do not matter. -/
theorem paid_column_break {K : Finset Stamp} {d u x : ℕ} (paid : Paid K d u x)
    (rows pre : List Stamp) (col : Token) (r : Stamp) (rs : List Stamp)
    (sorted : rows.Pairwise (fun i j => i.2.1 ≤ j.2.1))
    (column : rows.filter (fun k => decide (col ∈ k.1)) = pre ++ (r :: rs))
    (cut : d - (K.card - 1) < r.2.1) :
    ∀ i ∈ r :: rs, i ∉ K := by
  have sub := sorted.filter (fun k => decide (col ∈ k.1))
  rw [column,List.pairwise_append] at sub
  exact paid_sorted_break paid r rs sub.2.1 cut

end A403799
