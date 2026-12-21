import A401266Lean.RouteCandidate

/-! Swapping any two core points outside X preserves the existence of the required matching graph. This assertion concerns only the core, and does not require an automorphism of the whole ten-point system. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace SevenRoutes
variable {R : Points} {E : Family} {k : ℕ}
variable {M N G : Family} {e : ℕ → ℕ}
open RowSearch

theorem fixed_image {α : Type} [DecidableEq α] {T : Finset α} {e : α → α} (fix : ∀ i ∈ T, e i = i) : T.image e = T :=
  (image_congr (g := id) fix).trans image_id

theorem swap_inside (hx : x ∈ T) (hy : y ∈ T) : T.image (Equiv.swap x y) = T := by
  apply eq_of_subset_of_card_le _ (card_image_of_injective _ (Equiv.swap x y).injective).ge
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  by_cases a : j = x
  · simpa [a] using hy
  by_cases b : j = y
  · simpa [b] using hx
  rwa [Equiv.swap_apply_of_ne_of_ne a b]

theorem swap_outside (nx : x ∉ X) (ny : y ∉ X) : X.image (Equiv.swap x y) = X :=
  fixed_image fun _ hi => Equiv.swap_apply_of_ne_of_ne (fun eq => nx (eq ▸ hi)) (fun eq => ny (eq ▸ hi))

theorem Test.swap {r : ℕ → Family} (t : Test T X G R E r) (hx : x ∈ T \ X) (hy : y ∈ T \ X) :
    let f := Equiv.swap x y
    Test T X (rename f G) R E (fun i => rename f (r i)) := by
  have v := t.map (Equiv.swap x y).injective
  rw [swap_inside (sdiff_subset hx) (sdiff_subset hy),
    swap_outside (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2] at v
  exact v

theorem row_map (inj : Function.Injective e) (G : Family) (B : Points) (i : ℕ) :
    row (rename e G) (B.image e) (e i) = rename e (row G B i) := by
  ext p
  constructor
  · intro hp
    obtain ⟨sub,num,m⟩ := mem_row.mp hp
    obtain ⟨q,sq,rfl⟩ := subset_image_iff.mp sub
    rw [card_image_of_injective _ inj] at num
    obtain ⟨u,hu,eq⟩ := mem_image.mp m
    rw [← image_insert] at eq
    exact mem_image.mpr ⟨q,mem_row.mpr ⟨sq,num,(image_injective inj eq) ▸ hu⟩,rfl⟩
  · intro hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨sub,num,m⟩ := mem_row.mp hq
    exact mem_row.mpr ⟨image_mono _ sub,(card_image_of_injective _ inj).trans num,
      mem_image.mpr ⟨_,m,image_insert _ _ _⟩⟩

theorem swap_row (nx : x ∉ B) (ny : y ∉ B) (i : ℕ) :
    row (rename (Equiv.swap x y) H) B (Equiv.swap x y i) = row H B i := by
  have eq := row_map (Equiv.swap x y).injective H B i
  rw [swap_outside nx ny] at eq
  refine eq.trans ?_
  unfold rename
  apply fixed_image
  intro p hp
  have sub := (mem_row.mp hp).1
  exact swap_outside (fun hx => nx (sub hx)) (fun hy => ny (sub hy))

theorem swap_columns (na : a ∉ X) (nb : b ∉ X) (hx : x ∉ ({a,b} : Points))
    {l r : ℕ} (hl : l ∈ X) (hr : r ∈ X) (sub : ∀ p ∈ N, p ⊆ X)
    (eq : row H (base a b X) x = insert {a,l} (insert {b,r} N)) :
    row (rename (Equiv.swap a b) H) (base a b X) x = insert {a,r} (insert {b,l} N) := by
  have map := row_map (Equiv.swap a b).injective H (base a b X) x
  have fixed (u : ℕ) (hu : u ∈ X) : Equiv.swap a b u = u :=
    Equiv.swap_apply_of_ne_of_ne (fun e => na (e ▸ hu)) (fun e => nb (e ▸ hu))
  have stay : rename (Equiv.swap a b) N = N := by
    unfold rename
    apply fixed_image
    intro p hp
    exact fixed_image fun _ m => fixed _ (sub p hp m)
  simp only [mem_insert,mem_singleton,not_or] at hx
  rw [swap_inside (by simp [base]) (by simp [base]),
    Equiv.swap_apply_of_ne_of_ne hx.1 hx.2,eq] at map
  rw [map]
  unfold rename at stay ⊢
  simp only [image_insert,image_singleton,Equiv.swap_apply_left,Equiv.swap_apply_right,
    fixed l hl,fixed r hr,stay]
  exact insert_comm _ _ _

end SevenRoutes

end A401266Lean
