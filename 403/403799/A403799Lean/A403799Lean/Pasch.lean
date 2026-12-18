import A403799Lean.Orbits
import Mathlib.Data.Finset.Prod

/-! The rooted STS search uses the first two Pasch scores and the
first pair whose third point is still unlabelled. Both tests depend
only on the blocks in the proposed labelling. -/
namespace A403799
open Finset
open scoped Classical

/-- One increment is indexed by the unordered starting pair of blocks
and the common third point of a successful pairing. The order of the
four endpoints is existential, so swapping either block is harmless. -/
def Increment (P : Blocks 15) (v : Fin 15) (e : Blocks 15 × Fin 15) : Prop :=
  ∃ z a b c d : Fin 15,
    e.1 = {{z,a,b},{z,c,d}} ∧
    ({z,a,b} : Finset (Fin 15)) ∈ P ∧ ({z,c,d} : Finset (Fin 15)) ∈ P ∧
    ({a,c,e.2} : Finset (Fin 15)) ∈ P ∧ ({b,d,e.2} : Finset (Fin 15)) ∈ P ∧
    ({z,a,b,c,d,e.2} : Finset (Fin 15)).card = 6 ∧ v ∈ ({z,a,b,c,d,e.2} : Finset (Fin 15))

/-- If the two pairings gave the same third point, two blocks would
contain the same pair of points and have different third points. -/
lemma distinct_crossings (third : Fin 15 → Fin 15 → Fin 15)
    (undo : ∀ a c, a ≠ c → third a (third a c) = c)
    {a c d} (ac : a ≠ c) (ad : a ≠ d) (cd : c ≠ d) : third a c ≠ third a d := by
  intro eq
  exact cd ((undo a c ac).symm.trans ((congrArg (third a) eq).trans (undo a d ad)))

def moveEvent (p : Lab) (e : Blocks 15 × Fin 15) := (relabel p e.1,p e.2)

lemma event_undo (p : Lab) (e) : moveEvent p.symm (moveEvent p e) = e := by
  simp [moveEvent,relabel_undo]

lemma increment_move (p : Lab) {P v e} (h : Increment P v e) :
    Increment (relabel p P) (p v) (moveEvent p e) := by
  obtain ⟨z,a,b,c,d,he,A,B,C,D,sz,m⟩ := h
  have block (i j k : Fin 15) (t : ({i,j,k} : Finset (Fin 15)) ∈ P) :
      ({p i,p j,p k} : Finset (Fin 15)) ∈ relabel p P := by
    simpa [transport,relabel] using mem_image_of_mem (transport p) t
  refine ⟨p z,p a,p b,p c,p d,?_,block _ _ _ A,block _ _ _ B,block _ _ _ C,block _ _ _ D,?_,?_⟩
  · simp [moveEvent,he,relabel,transport]
  · have t := card_image_of_injective ({z,a,b,c,d,e.2} : Finset (Fin 15)) p.injective
    rw [sz] at t
    simpa [moveEvent] using t
  · simpa [moveEvent] using mem_image_of_mem p m

noncomputable def increments (P : Blocks 15) (v : Fin 15) :=
  (P.powerset ×ˢ (univ : Finset (Fin 15))).filter (Increment P v)

lemma mem_increments {P v e} : e ∈ increments P v ↔ Increment P v e :=
  by
    rw [increments,mem_filter]
    refine and_iff_right_of_imp ?_
    rintro ⟨z,a,b,c,d,he,A,B,_⟩
    exact mem_product.mpr ⟨mem_powerset.mpr (by rw [he]; exact insert_subset A (singleton_subset_iff.mpr B)),mem_univ _⟩

noncomputable def paschScore (P : Blocks 15) (v : Fin 15) :=
  (increments P v).card

theorem pasch_invariant (p : Lab) (P : Blocks 15) (v : Fin 15) :
    paschScore (relabel p P) (p v) = paschScore P v := by
  symm
  unfold paschScore
  apply card_bij (fun e _ => moveEvent p e)
  · intro e he
    exact mem_increments.mpr (increment_move p (mem_increments.mp he))
  · intro e _ f _ eq
    simpa [event_undo] using congrArg (moveEvent p.symm) eq
  · intro e he
    have h := increment_move p.symm (mem_increments.mp he)
    rw [relabel_undo,Equiv.symm_apply_apply] at h
    exact ⟨_,mem_increments.mpr h,event_undo p.symm e⟩

/-- Compare with the smallest score on the unused vertices. At the
second position this is the second order statistic, including ties. -/
def firstScores (s : Fin 15 → ℕ) : Prop :=
  ∀ i : Fin 15, i.val < 2 → ∀ j, i ≤ j → s i ≤ s j

/-- At each prefix, the first crossing pair in lexicographic order
forces the next label. Closed prefixes put no restriction on the choice. -/
def closureOrder (P : Blocks 15) : Prop :=
  ∀ i a b w : Fin 15, a < b → b < i → i ≤ w → ({a,b,w} : Finset (Fin 15)) ∈ P →
    (∀ x y z : Fin 15, x < y → y < i → i ≤ z → ({x,y,z} : Finset (Fin 15)) ∈ P →
      a < x ∨ (a = x ∧ b ≤ y)) → w = i

def stsOrder (Q : Blocks 15) := firstScores (paschScore Q) ∧ closureOrder Q

theorem order_iff (P : Blocks 15) (p : Lab) :
    (firstScores (fun i => paschScore P (p.symm i)) ∧ closureOrder (relabel p P)) ↔
    stsOrder (relabel p P) := by
  have eq : (fun i => paschScore P (p.symm i)) = paschScore (relabel p P) := by
    funext i
    simpa using (pasch_invariant p P (p.symm i)).symm
  rw [eq]; rfl

/-- For an attained key the restricted count still gives the stabilizer.
This applies to any accepted key, in particular the lexicographic minimum. -/
theorem sts_order_count (P Q : Blocks 15) (found : Q ∈ copies P) (ok : stsOrder Q) :
    ((univ : Finset Lab).filter fun p =>
      (firstScores (fun i => paschScore P (p.symm i)) ∧ closureOrder (relabel p P)) ∧
        relabel p P = Q).card = (labellings P P).card := by
  refine Eq.trans ?_ (accepted_count P Q stsOrder found ok)
  apply congrArg Finset.card
  apply filter_congr
  intro p _
  exact and_congr_left' (order_iff P p)

end A403799
