import A403799Lean.Symmetry
import A403799Lean.ExactCover

/-! Safe keys retain all blocks in the chosen labelling. The choice of
labelling need not be unique or even minimal for collision safety. -/
namespace A403799
open Finset

def transport {X : Type} [DecidableEq X] (p : Equiv.Perm X) (s : Finset X) := s.image p

lemma transport_trans {X : Type} [DecidableEq X] (p q : Equiv.Perm X) (s : Finset X) :
    transport (p.trans q) s = transport q (transport p s) := by
  simp [transport,image_image,Function.comp_def]

lemma transport_undo {X : Type} [DecidableEq X] (p : Equiv.Perm X) (s : Finset X) :
    transport p.symm (transport p s) = s := by
  simp [transport,image_image,Function.comp_def]

abbrev Blocks (n : ℕ) := Finset (Finset (Fin n))
def relabel {n} (p : Equiv.Perm (Fin n)) (P : Blocks n) := P.image (transport p)
def relabelFamily {n} (p : Equiv.Perm (Fin n)) (F : Finset (Blocks n)) :=
  F.image (relabel p)

lemma relabel_trans {n} (p q : Equiv.Perm (Fin n)) (P : Blocks n) :
    relabel (p.trans q) P = relabel q (relabel p P) := by
  rw [relabel,relabel,relabel,image_image]
  exact image_congr (fun s _ => transport_trans p q s)

lemma relabel_undo {n} (p : Equiv.Perm (Fin n)) (P : Blocks n) :
    relabel p.symm (relabel p P) = P := by
  simp [relabel,image_image,Function.comp_def,transport_undo]

theorem sts_collision {P Q : Blocks 15} {p q : Equiv.Perm (Fin 15)}
    (eq : relabel p P = relabel q Q) :
    relabel (p.trans q.symm) P = Q ∧ ∀ v, (p.trans q.symm) v = q.symm (p v) := by
  rw [relabel_trans,eq,relabel_undo]; exact ⟨rfl,fun _ => rfl⟩

/-- Decoding the pair type inserts both fixed classes before comparing
the remaining classes. The resulting key recovers the entire family. -/
theorem family_collision {F G : Finset (Blocks 15)} {p q : Equiv.Perm (Fin 15)}
    {first second : Blocks 15} {A B : Finset (Blocks 15)}
    (left : relabelFamily p F = insert first (insert second A))
    (right : relabelFamily q G = insert first (insert second B)) (key : A = B) :
    relabelFamily (p.trans q.symm) F = G := by
  have eq : relabelFamily p F = relabelFamily q G := by rw [left,right,key]
  have h := congrArg (relabelFamily q.symm) eq
  have t : relabelFamily q.symm (relabelFamily q G) = G := by
    simp [relabelFamily,image_image,Function.comp_def,relabel_undo]
  rw [t] at h
  rw [← h,relabelFamily,relabelFamily,relabelFamily,image_image]
  exact image_congr (fun s _ => relabel_trans p q.symm s)

/-- Transporting an old extension gives a legal extension of the new
representative; this also handles choosing just three anchor classes. -/
theorem extend_relabel {F H G : Finset (Blocks 15)} {p : Equiv.Perm (Fin 15)}
    (sub : F ⊆ H) (eq : relabelFamily p F = G) :
    G ⊆ relabelFamily p H ∧ (relabelFamily p H).card = H.card := by
  rw [← eq]
  refine ⟨image_mono _ sub,card_image_of_injective _ ?_⟩
  exact Function.LeftInverse.injective (fun P => relabel_undo p P)

def rowKey (f : Paint) (m : Mark) (i : Fin 13) :=
  ({x : Column f | covers f m i x},defect f m i,unmarked f m i,excess f m i)

lemma key_exact {f : Paint} {m : Mark} {i j}
    (eq : rowKey f m i = rowKey f m j) :
    (∀ x, covers f m i x ↔ covers f m j x) ∧ defect f m i = defect f m j ∧
    unmarked f m i = unmarked f m j ∧ excess f m i = excess f m j := by
  simp only [rowKey,Prod.mk.injEq] at eq
  exact ⟨fun x => Set.ext_iff.mp eq.1 x,eq.2⟩

/-- In a genuine solution the exact cover survives even projection to
column masks alone, as in the B=30 and B=31 pretests. -/
theorem project_masks {I X K : Type} {S : Finset I} {r : I → X → Prop}
    (h : Exact S r) (non : ∀ i ∈ S, ∃ x, r i x) (key : I → K) [DecidableEq K]
    (bits : K → X → Prop) (eq : ∀ i ∈ S, ∀ x, bits (key i) x ↔ r i x) :
    (S.image key).card = S.card ∧ Exact (S.image key) bits := by
  constructor
  · apply card_image_iff.mpr
    intro i hi j hj e
    obtain ⟨x,hx⟩ := non i hi
    have t := (eq i hi x).mpr hx
    rw [e] at t
    exact (h x).unique ⟨hi,hx⟩ ⟨hj,(eq j hj x).mp t⟩
  · intro x
    obtain ⟨i,⟨hi,hx⟩,u⟩ := h x
    refine ⟨key i,⟨mem_image_of_mem key hi,(eq i hi x).mpr hx⟩,?_⟩
    rintro k ⟨hk,hb⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact congrArg key (u j ⟨hj,(eq j hj x).mp hb⟩)

end A403799
