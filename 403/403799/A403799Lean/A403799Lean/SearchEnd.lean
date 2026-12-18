import A403799Lean.Catalogue

/-! The negative input only tests decodings of lifted compact covers.
Neither a hidden colouring nor a forbidden-colouring hypothesis occurs
in the domains of the finite checks. -/
namespace A403799
open Finset
open scoped Classical

def rowFor (F : Bundle) (X : Blocks 15) (a : RawRow) :=
  let T := allBlocks F X
  Generated T X (unusedEdges T) (T.card - 30) (F.card - 2) a

def Ready (F : Bundle) (X : Blocks 15) (K : Finset Stamp) :=
  K.card + F.card = 13 ∧
  Peels usesSlot (fun k => ∃ a, rowFor F X a ∧ compress a = k)
    (fun _ _ => True) K (slots (allBlocks F X) X (unusedEdges (allBlocks F X)))

/-- The indices are colour names, so any ordering of a selected cover
is allowed. Full classes only supply arms. -/
structure Lifted (F : Bundle) (X : Blocks 15) (K : Finset Stamp)
    (J : Finset Label) (R : Label → RawRow) : Prop where
  fixed : J.image (fun i => (R i).arms) = F
  distinct : J.card = F.card
  clean : ∀ i ∈ J, (R i).singles = ∅ ∧ (∀ v, (R i).stars v = ∅) ∧
    (R i).missingPts = ∅ ∧ (R i).marks = ∅
  rows : ∀ i ∈ univ \ J, rowFor F X (R i)
  selected : keysOf (univ \ J) R = K
  injective : Set.InjOn (compress ∘ R) (↑(univ \ J) : Set Label)
  costs : (∑ i, cost3 (R i)) = 30 ∧ (∑ i, uCost (R i)) + 30 = (allBlocks F X).card ∧
    (∑ i, xCost (R i)) + 30 = (allBlocks F X).card
  last : F.card = 7 → ∀ i ∈ univ \ J, 4 ≤ weight (R i)

variable {f : Paint} {m : Mark}

lemma clean_full (hf : Valid f) (hm : Marked f m) {i} (hi : i ∈ full f) :
    (raw f m i).singles = ∅ ∧ (∀ v, (raw f m i).stars v = ∅) ∧
    (raw f m i).missingPts = ∅ ∧ (raw f m i).marks = ∅ := by
  have d := decomposition f (by decide) hf i
  have b : numCenters f i = 5 := (mem_filter.mp hi).2
  have a := (mark_le f m hm i).1
  refine ⟨card_eq_zero.mp (show spare f i = 0 by omega),?_,
    card_eq_zero.mp (show missing f i = 0 by omega),
    card_eq_zero.mp (show marks m i = 0 by omega)⟩
  intro v
  apply card_eq_zero.mp
  rw [bottom_count hf]
  have le := single_le_sum (s := univ) (f := fun w => baseCount f w i)
    (fun _ _ => Nat.zero_le _) (mem_univ v)
  change baseCount f v i ≤ ∑ w, baseCount f w i at le
  omega

theorem ready_projection (hf : Valid f) (h : Candidate15 f m) :
    Ready (classes f) (packed (extras f)) (keysOf (rest f) (raw f m)) := by
  obtain ⟨size,tree⟩ := compressed_branch hf h
  constructor
  · rw [size,class_count hf,rest,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin]
    have le := card_le_univ (full f)
    rw [Fintype.card_fin] at le
    omega
  · unfold rowFor
    simp only [packed_all,unused_projection,pack_card hf,class_count hf]
    exact tree

theorem lifted_projection (hf : Valid f) (h : Candidate15 f m) :
    Lifted (classes f) (packed (extras f)) (keysOf (rest f) (raw f m)) (full f) (raw f m) := by
  refine ⟨rfl,(class_count hf).symm,fun _ hi => clean_full hf h.marks_ok hi,?_,rfl,?_,?_,?_⟩
  · intro i hi
    unfold rowFor
    simp only [packed_all,unused_projection,pack_card hf,class_count hf]
    exact generated_rows hf h hi
  · apply card_image_iff.mp
    exact (compressed_branch hf h).1
  · rw [packed_all,pack_card hf]
    have c := fun i => raw_costs hf h.marks_ok i
    simp only [fun i => (c i).1,fun i => (c i).2.1,fun i => (c i).2.2,
      ← mul_sum,h.budget.2.2]
    exact ⟨rfl,h.budget.1,h.budget.2.1⟩
  · rw [class_count hf]
    intro t i hi
    simp only [weight,bottom_count hf]
    exact h.seven t i hi

/-- External tasks: cover uncoloured families and reject every
generated lift on those representatives. -/
def Negative15 := ∃ reps : Finset Bundle,
  Catalogue reps ∧
  ∀ F ∈ reps, ∀ X, Packing F X → ∀ K, Ready F X K →
    ∀ J R, Lifted F X K J R → passes (decode R) = false

theorem lower15 (checked : Negative15) : ¬ Feasible 15 13 := by
  rintro ⟨f,hf⟩
  obtain ⟨reps,cover,test⟩ := checked
  have size := (parallel_projection hf).size
  obtain ⟨p,hp⟩ := catalogue_complete hf cover (classes f) (Subset.refl _) (by omega) size.2
  let c := push p f
  have hc : Valid c := push_valid p f hf
  have mem : classes c ∈ reps := by
    rw [show classes c = relabelFamily p (classes f) from push_classes p f]
    exact hp
  obtain ⟨m,h⟩ := projection15 hc
  have bad := test _ mem _ (packing_projection hc h) _ (ready_projection hc h)
    _ _ (lifted_projection hc h)
  rw [decode_passes hc m] at bad
  contradiction

end A403799
