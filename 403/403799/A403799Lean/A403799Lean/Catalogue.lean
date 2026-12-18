import A403799Lean.SearchPacking

/-! Coverage by growing representatives of smaller parallel families. -/
namespace A403799
open Finset

def parentSize (n : ℕ) := if n = 3 then 2 else if n = 7 then 6 else 3

def PartialFamily (F : Bundle) : Prop :=
  (∀ A ∈ F, A.card = 5 ∧ A.biUnion id = univ ∧ ∀ s ∈ A, s.card = 3) ∧
  Set.Pairwise (↑F : Set (Blocks 15)) (fun A B => ∀ s ∈ A, ∀ t ∈ B, Compatible s t)

lemma partial_of_subset {f : Paint} (hf : Valid f) {H : Bundle}
    (sub : H ⊆ classes f) : PartialFamily H := by
  have h := parallel_projection hf
  exact ⟨fun A ha => h.parts A (sub ha),
    fun _ ha _ hb ne => h.separate (sub ha) (sub hb) ne⟩

lemma family_trans (p q : Equiv.Perm Point) (F : Bundle) :
    relabelFamily (p.trans q) F = relabelFamily q (relabelFamily p F) := by
  simp only [relabelFamily,image_image]
  exact image_congr (fun A _ => relabel_trans p q A)

/-- The omitted pair in a key consists of two distinct classes.
Both must be restored before comparing the full families. -/
def KeyMatch (F G : Bundle) : Prop :=
  ∃ (p q : Equiv.Perm Point) (x y : Blocks 15) (A : Bundle),
    x ≠ y ∧ x ∉ A ∧ y ∉ A ∧
    relabelFamily p F = insert x (insert y A) ∧
    relabelFamily q G = insert x (insert y A)

/-- The pair seeds are included in reps. Only supersets of stored
parents need to be checked at each growth step. -/
structure Catalogue (reps : Finset Bundle) : Prop where
  pair : ∀ F, PartialFamily F → F.card = 2 → ∃ p : Equiv.Perm Point, relabelFamily p F ∈ reps
  grow : ∀ A ∈ reps, ∀ H, PartialFamily H → A ⊆ H → A.card = parentSize H.card →
    3 ≤ H.card → H.card ≤ 7 → ∃ G ∈ reps, KeyMatch H G

theorem catalogue_complete {f : Paint} (hf : Valid f) {reps : Finset Bundle}
    (cat : Catalogue reps) (H : Bundle) (sub : H ⊆ classes f)
    (lo : 2 ≤ H.card) (hi : H.card ≤ 7) :
    ∃ p : Equiv.Perm Point, relabelFamily p H ∈ reps := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases eq : H.card = 2
    · exact cat.pair H (partial_of_subset hf sub) eq
    have d : 2 ≤ parentSize H.card ∧ parentSize H.card < H.card := by
      unfold parentSize
      split_ifs <;> omega
    obtain ⟨S,hs,cnt⟩ := exists_subset_card_eq d.2.le
    have ss : S ⊂ H := ⟨hs, fun rev => by have := card_le_card rev; omega⟩
    obtain ⟨p,hp⟩ := ih S ss (hs.trans sub) (by omega) (by omega)
    have ext := extend_relabel (p := p) hs rfl
    have sa := (extend_relabel (p := p) (Subset.refl S) rfl).2
    have sub' : relabelFamily p H ⊆ classes (push p f) := by
      rw [push_classes]
      exact image_mono _ sub
    obtain ⟨G,hG,q,r,_,_,_,_,_,_,l,u⟩ :=
      cat.grow _ hp _ (partial_of_subset (push_valid p f hf) sub') ext.1
        (by rw [ext.2,sa,cnt]) (by rw [ext.2]; omega) (by rw [ext.2]; omega)
    refine ⟨p.trans (q.trans r.symm),?_⟩
    rw [family_trans,family_collision l u rfl]
    exact hG

end A403799
