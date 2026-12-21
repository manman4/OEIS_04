import A401266Lean.TwinCompatibility

/-! A row of the isolated triple consists of one internal pair and one edge at each root, with four different endpoints on the eleven-point side. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}

def tripleRow (a b : ℕ) (e : Points) (l r : ℕ) : Family := {e,{a,l},{b,r}}

theorem Oriented.at_anchor (o : Oriented V H a b c d A C)
    (hy : y ∈ ({a,b} : Points))
    (hd : degree (row H (base a b C) x) y = 1) :
    ∃ l ∈ C, ({y,l} : Points) ∈ row H (base a b C) x := by
  obtain ⟨p,hp⟩ := card_eq_one.mp hd
  have mem : p ∈ (row H (base a b C) x).filter (fun p => y ∈ p) := by rw [hp]; simp
  obtain ⟨hm,yp⟩ := mem_filter.mp mem
  obtain ⟨sub,sz,_⟩ := mem_row.mp hm
  have one : (p.erase y).card = 1 := by rw [card_erase_of_mem yp,sz]
  obtain ⟨l,hl⟩ := card_eq_one.mp one
  have eq := insert_erase yp
  rw [hl] at eq
  subst p
  have ln : l ≠ y := by rintro rfl; simp at sz
  have lm := sub (show l ∈ ({y,l} : Points) by simp)
  have no := o.root_edge hm
  refine ⟨l,?_,hm⟩
  by_contra miss
  apply no
  intro i hi
  have ne := o.frame.ne
  simp only [base,mem_insert,mem_singleton] at lm hi hy ⊢
  grind


variable {z : ℕ} {P Q : Points}

namespace TwinGroups
variable (g : TwinGroups Y (restrict H Y) D z P Q)
    (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (cx : (restrict H X).card = 12)
include g
include s h hv hc

theorem row_form (hx : x ∈ D) :
    ∃ e ∈ row H X x, ∃ l ∈ X, ∃ r ∈ X, l ≠ r ∧ l ∉ e ∧ r ∉ e ∧
      row H (base a b X) x = tripleRow a b e l r := by
  have o : Oriented V H a b c d Y X := Or.inr s
  have hx' := g.sub hx
  have nx : x ∉ base a b X := by rw [o.base_eq]; simp [hx']
  obtain ⟨da,db,de⟩ := (o.root_rows h hv hc hx').1 s.cy
  rw [g.iso.one hx] at de
  obtain ⟨e,he⟩ := card_eq_one.mp de
  have em : e ∈ row H X x := by rw [he]; simp
  obtain ⟨l,hl,el⟩ := o.at_anchor (show a ∈ ({a,b} : Points) by simp) da
  obtain ⟨r,hr,er⟩ := o.at_anchor (show b ∈ ({a,b} : Points) by simp) db
  obtain ⟨sub,sz,ht⟩ := mem_row.mp em
  have ebe : e ∈ row H (base a b X) x := mem_row.mpr
    ⟨fun _ hi => mem_insert_of_mem (mem_insert_of_mem (sub hi)),sz,ht⟩
  have away := fun i (hi : i ∈ e) => o.flip.root_away (sub hi)
  have na : e ≠ {a,l} := fun eq => away a (eq.symm ▸ mem_insert_self _ _) (by simp)
  have nb : e ≠ {b,r} := fun eq => away b (eq.symm ▸ mem_insert_self _ _) (by simp)
  have ne : ({a,l} : Points) ≠ {b,r} := by
    intro eq
    exact o.root_edge el (insert_subset (mem_insert_self _ _)
      (singleton_subset_iff.mpr (by rw [eq]; simp)))
  refine ⟨e,em,l,hl,r,hr,?_,?_,?_,?_⟩
  · rintro rfl
    exact disjoint_left.mp (h.row_matching nx el er ne) (show l ∈ ({a,l} : Points) by simp) (by simp)
  · exact fun m => disjoint_left.mp (h.row_matching nx ebe el na) m (by simp)
  · exact fun m => disjoint_left.mp (h.row_matching nx ebe er nb) m (by simp)
  · symm
    apply eq_of_subset_of_card_le (insert_subset ebe (insert_subset el (singleton_subset_iff.mpr er)))
    rw [o.base_row h hv hc hx',s.cy,g.iso.one hx]
    simp [ne,na,nb]

end TwinGroups

end A401266Lean
