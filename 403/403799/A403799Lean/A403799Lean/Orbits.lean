import A403799Lean.Relabel
import Mathlib.Data.Fintype.Perm

/-! Labelled orbit checks. Here p maps the old points to their new
labels, so it is the inverse of the C++ array perm. -/
namespace A403799
open Finset
abbrev Lab := Equiv.Perm (Fin 15)

def copies (P : Blocks 15) := (univ : Finset Lab).image (fun p => relabel p P)
def labellings (P Q : Blocks 15) := (univ : Finset Lab).filter fun p => relabel p P = Q

lemma fibre_size (P : Blocks 15) (q : Lab) :
    (labellings P (relabel q P)).card = (labellings P P).card := by
  symm
  apply card_bij (fun p _ => p.trans q)
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _,by rw [relabel_trans,(mem_filter.mp hp).2]⟩
  · intro p _ r _ e
    apply Equiv.ext
    intro x
    have he : q (p x) = q (r x) := congrArg (fun t : Lab => t x) e
    exact q.injective he
  · intro r hr
    refine ⟨r.trans q.symm,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [relabel_trans,(mem_filter.mp hr).2,relabel_undo]
    · ext x; simp

theorem orbit_formula (P : Blocks 15) :
    (copies P).card * (labellings P P).card = Nat.factorial 15 := by
  have cnt := card_eq_sum_card_fiberwise (s := (univ : Finset Lab)) (t := copies P)
    (f := fun p => relabel p P) (fun p _ => show relabel p P ∈ copies P from mem_image.mpr ⟨p,mem_univ _,rfl⟩)
  have eq : ∀ Q ∈ copies P, (labellings P Q).card = (labellings P P).card := by
    intro Q hQ
    obtain ⟨q,_,rfl⟩ := mem_image.mp hQ
    exact fibre_size P q
  change (univ : Finset Lab).card = ∑ Q ∈ copies P, (labellings P Q).card at cnt
  rw [sum_congr rfl eq,sum_const,card_univ,Fintype.card_perm,
    Fintype.card_fin] at cnt
  exact cnt.symm

/-- Any restriction decided from the labelled blocks alone retains
the entire fibre of every accepted key. -/
theorem accepted_count (P Q : Blocks 15) (accept : Blocks 15 → Prop)
    [DecidablePred accept] (found : Q ∈ copies P) (ok : accept Q) :
    ((univ : Finset Lab).filter fun p => accept (relabel p P) ∧ relabel p P = Q).card =
      (labellings P P).card := by
  obtain ⟨q,_,rfl⟩ := mem_image.mp found
  rw [← fibre_size P q]
  congr 1
  ext p
  simp only [labellings,mem_filter,mem_univ,true_and]
  exact ⟨And.right,fun e => ⟨e.symm ▸ ok,e⟩⟩

/-- The mass check counts the union of the represented orbits.
The equality alone says nothing about orbits omitted from the input. -/
theorem labelled_mass (S : Finset (Blocks 15))
    (unique : ∀ P ∈ S, ∀ Q ∈ S, ∀ p : Lab, relabel p P = Q → P = Q) :
    (S.biUnion copies).card = ∑ P ∈ S, Nat.factorial 15 / (labellings P P).card := by
  have dis : Set.PairwiseDisjoint (↑S : Set (Blocks 15)) copies := by
    intro P hp Q hq ne
    apply disjoint_left.mpr
    intro A a b
    obtain ⟨p,_,rfl⟩ := mem_image.mp a
    obtain ⟨q,_,e⟩ := mem_image.mp b
    exact ne (unique P hp Q hq _ (sts_collision e.symm).1)
  rw [card_biUnion dis]
  apply sum_congr rfl
  intro P _
  have pos : 0 < (labellings P P).card := by
    refine card_pos.mpr ⟨Equiv.refl _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have idt : transport (Equiv.refl (Fin 15)) = id := by funext s; simp [transport]
    rw [relabel,idt,image_id]
  rw [← orbit_formula P,Nat.mul_div_cancel _ pos]

end A403799
