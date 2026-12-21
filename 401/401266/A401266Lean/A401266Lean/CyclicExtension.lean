import A401266Lean.CyclicOrbits

/-! Exact one-point extension criterion, and the obstruction to adding two points. -/

namespace A401266Lean.Cyclic
open Finset

abbrev good (T : Points) := ∀ x ∈ T, ∀ y ∈ T, x ≠ y → third x y ∉ T

def extras (T : Points) := (V \ T).filter fun z =>
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → third x y ≠ z

variable {T S : Points} {z : ℕ}

theorem outside (hs : S ⊆ V) (hf : Free blocks S) : good S := by
  intro x hx y hy hxy hz
  exact hf _ (third_mem x (hs hx) y (hs hy) hxy)
    (insert_subset hz (insert_subset hx (singleton_subset_iff.mpr hy)))

theorem extension_iff (ht : T ⊆ V) (hf : Free blocks T) (hz : z ∈ V \ T) :
    Free blocks (insert z T) ↔ z ∈ extras T := by
  rw [system.free_insert (Subset.refl T),and_iff_right hf]
  constructor
  · intro h
    refine mem_filter.mpr ⟨hz,?_⟩
    intro x hx y hy hxy he
    have hb := third_mem x (ht hx) y (ht hy) hxy
    rw [he] at hb
    have hp : ({x,y} : Points) ⊆ T := insert_subset hx (singleton_subset_iff.mpr hy)
    exact h _ (mem_row.mpr ⟨hp,card_eq_two.mpr ⟨_,_,hxy,rfl⟩,hb⟩) hp
  · intro h p hp _
    obtain ⟨hs,hc,hb⟩ := mem_row.mp hp
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
    have hx := hs (mem_insert_self _ _)
    have hy := hs (by simp : y ∈ ({x,y} : Points))
    have he := linear_iff_unique_pair.mp system.linear {x,y}
      (card_eq_two.mpr ⟨_,_,hxy,rfl⟩) _ hb _ (third_mem x (ht hx) y (ht hy) hxy)
      (subset_insert _ _) (subset_insert _ _)
    have hz' : z ∈ insert (third x y) ({x,y} : Points) := he ▸ mem_insert_self _ _
    exact (mem_filter.mp h).2 x hx y hy hxy
      ((mem_insert.mp hz').resolve_right (fun hh => (mem_sdiff.mp hz).2 (hs hh))).symm

set_option maxHeartbeats 5000000 in
theorem obstruction : ∀ t ∈ seeds, good t →
    ∀ x ∈ extras t, ∀ y ∈ extras t, x ≠ y → third x y ∈ t := by
  decide +kernel

theorem cannot_extend (ht : T ∈ seeds) (hs : S ⊆ V) (hf : Free blocks S)
    (h8 : S.card = 8) (hsub : T ⊆ S) : False := by
  obtain ⟨h6,hv⟩ := representative_counts.2.2.2.2 T ht
  have hh := hf.subset hsub
  have incl : S \ T ⊆ extras T := by
    intro z hz
    obtain ⟨hz',hn⟩ := mem_sdiff.mp hz
    exact (extension_iff hv hh (mem_sdiff.mpr ⟨hs hz',hn⟩)).mp
      (hf.subset (insert_subset hz' hsub))
  have h2 : (S \ T).card = 2 := by rw [card_sdiff_of_subset hsub,h8,h6]
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp h2
  have hx : x ∈ S \ T := by rw [he]; simp
  have hy : y ∈ S \ T := by rw [he]; simp
  exact outside hs hf x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hxy
    (hsub (obstruction _ ht (outside hv hh) x (incl hx) y (incl hy) hxy))

end A401266Lean.Cyclic
