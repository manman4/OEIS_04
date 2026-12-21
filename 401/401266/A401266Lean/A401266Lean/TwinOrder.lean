import A401266Lean.TwinRow

/-! Order three distinct pair labels by any injective numerical code. One common exchange of the anchors orders the first row's endpoints. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}

theorem order_three (hc : D.card = 3) (key : ℕ → ℕ) (inj : Set.InjOn key D) :
    ∃ i j k, D = {i,j,k} ∧ key i < key j ∧ key j < key k := by
  obtain ⟨i,hi,mi⟩ := exists_min_image D key (card_pos.mp (by omega))
  have sz := card_erase_of_mem hi
  rw [hc] at sz
  obtain ⟨j,k,ne,eq⟩ := card_eq_two.mp sz
  have hj : j ∈ D.erase i := by rw [eq]; simp
  have hk : k ∈ D.erase i := by rw [eq]; simp
  obtain ⟨ji,jd⟩ := mem_erase.mp hj
  obtain ⟨ki,kd⟩ := mem_erase.mp hk
  have ij := lt_of_le_of_ne (mi j jd) (fun e => ji (inj jd hi e.symm))
  have ik := lt_of_le_of_ne (mi k kd) (fun e => ki (inj kd hi e.symm))
  have he := insert_erase hi
  rw [eq] at he
  rcases lt_or_gt_of_ne (mt (inj jd kd) ne) with l|l
  · exact ⟨i,j,k,he.symm,ij,l⟩
  · exact ⟨i,k,j,he.symm.trans (congrArg (insert i) (insert_comm j k ∅)),ik,l⟩

theorem orient_rows (e : ℕ → Points) (l r : ℕ → ℕ) (i : ℕ) (ne : l i ≠ r i) (a b : ℕ) :
    ∃ a' b' l' r', ((a' = a ∧ b' = b ∧ l' = l ∧ r' = r) ∨
      (a' = b ∧ b' = a ∧ l' = r ∧ r' = l)) ∧ l' i < r' i ∧
      ∀ j, tripleRow a' b' (e j) (l' j) (r' j) = tripleRow a b (e j) (l j) (r j) := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨a,b,l,r,.inl ⟨rfl,rfl,rfl,rfl⟩,lt,fun _ => rfl⟩
  · refine ⟨b,a,r,l,.inr ⟨rfl,rfl,rfl,rfl⟩,gt,?_⟩
    intro j
    exact congrArg (insert (e j)) (insert_comm _ _ ∅)


variable {z : ℕ} {P Q : Points}

namespace TwinGroups
variable (g : TwinGroups Y (restrict H Y) D z P Q)
    (s : Sides V H a b c d X Y) (h : System V H) (hv : V.card = 23) (hc : H.card = 83)
    (cx : (restrict H X).card = 12)
include g
include s h hv hc

theorem ordered_rows (code : Points → ℕ) (inj : Function.Injective code) :
    ∃ (e : ℕ → Points) (l r : ℕ → ℕ) (i j k : ℕ),
      D = {i,j,k} ∧ code (e i) < code (e j) ∧ code (e j) < code (e k) ∧
      ∀ x ∈ D, e x ∈ row H X x ∧ l x ∈ X ∧ r x ∈ X ∧ l x ≠ r x ∧
        l x ∉ e x ∧ r x ∉ e x ∧ row H (base a b X) x = tripleRow a b (e x) (l x) (r x) := by
  have aux (x : ℕ) : ∃ (p : Points) (l r : ℕ), x ∈ D →
      p ∈ row H X x ∧ l ∈ X ∧ r ∈ X ∧ l ≠ r ∧ l ∉ p ∧ r ∉ p ∧
      row H (base a b X) x = tripleRow a b p l r := by
    by_cases hx : x ∈ D
    · obtain ⟨p,hp,l,hl,r,hr,ht⟩ := g.row_form s h hv hc hx
      exact ⟨p,l,r,fun _ => ⟨hp,hl,hr,ht⟩⟩
    · exact ⟨∅,0,0,fun m => (hx m).elim⟩
  choose e l r use using aux
  have sep : Set.InjOn (fun x => code (e x)) D := by
    intro x hx y hy eq
    by_contra ne
    have nx : x ∉ X := fun m => disjoint_left.mp s.dis m (g.sub hx)
    exact disjoint_left.mp (h.rows_disjoint nx ne) (use x hx).1
      (show e x ∈ row H X y by rw [inj eq]; exact (use y hy).1)
  obtain ⟨i,j,k,eq,u,v⟩ := order_three (h.triple _ g.block) _ sep
  exact ⟨e,l,r,i,j,k,eq,u,v,use⟩

end TwinGroups

end A401266Lean
