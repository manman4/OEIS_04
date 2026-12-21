import A401266Lean.SelectedTests

/-! For any injective numbering of the chosen rows, orient each pair downwards. Only the two pairs after the seed are sorted. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace SevenOutside
variable {W : Points} {D : Family} (g : SevenOutside V T H D W)
include g

theorem orient {f : ℕ → ℕ} (inj : Set.InjOn f W) :
    ∃ a b : Points → ℕ, ∀ p ∈ D, p = {a p,b p} ∧ f (b p) < f (a p) := by
  have e (p : Points) (hp : p ∈ D) : ∃ x y, p = ({x,y} : Points) ∧ f y < f x := by
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (g.pairs.size _ hp)
    have nn : f x ≠ f y := fun he => ne (inj (g.pairs.sub _ hp (by simp))
      (g.pairs.sub _ hp (by simp)) he)
    rcases lt_or_gt_of_ne nn with lt|gt
    · exact ⟨y,x,pair_comm _ _,lt⟩
    · exact ⟨x,y,rfl,gt⟩
  choose! a b he using e
  exact ⟨a,b,he⟩

theorem order_after_seed {f : ℕ → ℕ} (inj : Set.InjOn f W) {p : Points} (hp : p ∈ D)
    {a : Points → ℕ} (ha : ∀ u ∈ D, a u ∈ u) :
    ∃ q ∈ D, ∃ r ∈ D, D.erase p = {q,r} ∧ f (a r) < f (a q) := by
  obtain ⟨q,r,ne,eq⟩ := card_eq_two.mp (show (D.erase p).card = 2 by
    rw [card_erase_of_mem hp,g.three])
  have hq : q ∈ D := erase_subset p D (by rw [eq]; simp)
  have hr : r ∈ D := erase_subset p D (by rw [eq]; simp)
  have nq : f (a q) ≠ f (a r) := by
    intro e
    have he := inj (g.pairs.sub q hq (ha _ hq)) (g.pairs.sub r hr (ha _ hr)) e
    exact disjoint_left.mp (g.pairs.sep hq hr ne) (ha _ hq) (he.symm ▸ ha _ hr : a q ∈ r)
  rcases lt_or_gt_of_ne nq with lt|gt
  · exact ⟨r,hr,q,hq,eq.trans (pair_comm _ _),lt⟩
  · exact ⟨q,hq,r,hr,eq,gt⟩

theorem row_numbering (h : System V H) {idRow : Family → ℕ}
    (inj : Set.InjOn idRow (W.image (row H T))) :
    Set.InjOn (fun x => idRow (row H T x)) W := by
  intro x hx y hy he
  have eq := inj (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) he
  by_contra ne
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (row H T x).card by rw [g.full _ hx]; decide)
  exact disjoint_left.mp (h.rows_disjoint (mem_sdiff.mp (g.sub hx)).2 ne) hp (eq ▸ hp)

end SevenOutside

end A401266Lean
