import A401266Lean.Links
import A401266Lean.Small

/-! A ternary affine space. Points are encoded by three base-three digits,
most significant digit first. The small coordinate identities are checked
by kernel reduction. -/

namespace A401266Lean.Affine
open Finset

def negSum (x y : ℕ) := (2 * (x + y)) % 3

def third (x y : ℕ) :=
  9 * negSum (x / 9) (y / 9) + 3 * negSum (x / 3) (y / 3) + negSum x y

/-- Linear forms with first nonzero coefficient normalized to one. -/
def dir (i x : ℕ) :=
  if i < 9 then (x / 9 + (i / 3) * (x / 3) + (i % 3) * x) % 3
  else if i < 12 then (x / 3 + (i % 3) * x) % 3 else x % 3

def plane (i c : ℕ) := (range 27).filter fun x => dir i x = c

set_option maxHeartbeats 4000000 in
theorem coordinate_laws : ∀ x ∈ range 27, ∀ y ∈ range 27, x ≠ y →
    third x y < 27 ∧ x ≠ third x y ∧ y ≠ third x y ∧
    third y x = third x y ∧ third x (third x y) = y ∧ third (third x y) x = y := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem plane_card : ∀ i ∈ range 13, ∀ c ∈ range 3, (plane i c).card = 9 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem parallel : ∀ x ∈ range 27, ∀ y ∈ range 27, x ≠ y →
    ((range 13).filter fun i => dir i x = dir i y).card = 4 ∧
    ∀ i ∈ range 13, dir i x = dir i y → dir i (third x y) = dir i x := by
  decide +kernel

def lines : Family := ((range 27).powersetCard 3).filter fun t =>
  ∀ x ∈ t, ∀ y ∈ t, x ≠ y → third x y ∈ t

theorem line_mem {x y : ℕ} (hx : x ∈ range 27) (hy : y ∈ range 27) (hne : x ≠ y) :
    {x, y, third x y} ∈ lines := by
  obtain ⟨hb,hx',hy',hs,ha,hb'⟩ := coordinate_laws x hx y hy hne
  obtain ⟨_,_,_,_,hc,hd⟩ := coordinate_laws y hy x hx (Ne.symm hne)
  rw [hs] at hc hd
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,card_eq_three.mpr
    ⟨_,_,_,hne,hx',hy',rfl⟩⟩,?_⟩
  · exact insert_subset hx (insert_subset hy (singleton_subset_iff.mpr (mem_range.mpr hb)))
  · simp only [mem_insert, mem_singleton]
    grind

theorem system : System (range 27) lines where
  inside _ ht := (mem_powersetCard.mp (mem_filter.mp ht).1).1
  triple _ ht := (mem_powersetCard.mp (mem_filter.mp ht).1).2
  linear := by
    apply linear_iff_unique_pair.mpr
    intro p hp t ht u hu hpt hpu
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hp
    have eq : ∀ e ∈ lines, ({x,y} : Points) ⊆ e → {x,y,third x y} = e := by
      intro e he hs
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp (mem_filter.mp he).1
      have hx := hs (mem_insert_self _ _)
      have hy := hs (by simp : y ∈ ({x,y} : Points))
      have hz := (mem_filter.mp he).2 x hx y hy hxy
      have hl := line_mem (hsub hx) (hsub hy) hxy
      exact eq_of_subset_of_card_le
        (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
        (by rw [hcard,(mem_powersetCard.mp (mem_filter.mp hl).1).2])
    exact (eq t ht hpt).symm.trans (eq u hu hpu)

theorem plane_complete {i : ℕ} (hi : i ∈ range 13) (c : ℕ) :
    CompleteOn lines (plane i c) := by
  intro p hp
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
  obtain ⟨hx,hxc⟩ := mem_filter.mp (hs (mem_insert_self _ _))
  obtain ⟨hy,hyc⟩ := mem_filter.mp (hs (by simp : y ∈ ({x,y} : Points)))
  have hb := (coordinate_laws x hx y hy hxy).1
  have he := (parallel x hx y hy hxy).2 i hi (hxc.trans hyc.symm)
  refine ⟨third x y,mem_filter.mpr ⟨mem_range.mpr hb, he.trans hxc⟩,?_⟩
  rw [show insert (third x y) ({x,y} : Points) = {x,y,third x y} by
    ext z; simp only [mem_insert, mem_singleton]; grind]
  exact line_mem hx hy hxy

theorem nine_upper : f 9 ≤ 4 := by
  have hi : 0 ∈ range 13 := by decide
  have hc := plane_card 0 hi 0 (by decide)
  have hb := f_le_alpha (system.restrictTo (plane 0 0))
  rw [hc] at hb
  exact hb.trans (alpha_le.mpr fun _ hs hf =>
    system.plane_bound (plane_complete hi _) hc hs ((free_restrict hs).mp hf))

theorem five_to_nine {n : ℕ} (hn : 5 ≤ n) (hn' : n ≤ 9) : f n = 4 :=
  le_antisymm ((f_mono hn').trans nine_upper) (four_le_f_five.trans (f_mono hn))

end A401266Lean.Affine
