import A401266Lean.Pairs

/-! Possible block counts at order 23. Only the lower bound on each
17-point restriction requires an input from the enumeration. -/

namespace A401266Lean
open Finset

theorem System.neighbor_iff {V : Points} {H : Family} (h : System V H) {x y : ℕ}
    (hne : y ≠ x) : y ∈ neighbors H V x ↔ ∃ t ∈ H, x ∈ t ∧ y ∈ t := by
  constructor
  · intro hy
    obtain ⟨p,hp,hy⟩ := mem_biUnion.mp hy
    exact ⟨insert x p,(mem_row.mp hp).2.2,mem_insert_self _ _,mem_insert_of_mem hy⟩
  · rintro ⟨t,ht,hx,hy⟩
    exact mem_biUnion.mpr ⟨t.erase x,mem_row.mpr
      ⟨erase_subset_erase _ (h.inside _ ht),by rw [card_erase_of_mem hx,h.triple _ ht],
        by rwa [insert_erase hx]⟩,mem_erase.mpr ⟨hne,hy⟩⟩

variable {V : Points} {H : Family} {x y : ℕ}

theorem System.unused_iff (h : System V H) (hx : x ∈ V) :
    y ∈ V.erase x \ neighbors H V x ↔ ({x,y} : Points) ∈ unused H V := by
  constructor
  · intro hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    refine mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hx (singleton_subset_iff.mpr hy),card_eq_two.mpr ⟨_,_,hne.symm,rfl⟩⟩,?_⟩
    intro t ht hs
    exact hn ((h.neighbor_iff hne).mpr ⟨t,ht,hs (by simp),hs (by simp)⟩)
  · intro hp
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
    have hne : y ≠ x := by rintro rfl; simp at hc
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,hs (by simp)⟩,?_⟩
    intro hy
    obtain ⟨t,ht,hx',hy'⟩ := (h.neighbor_iff hne).mp hy
    exact hu t ht (insert_subset hx' (singleton_subset_iff.mpr hy'))

theorem System.not_one_unused (h : System V H) (hv : V.card = 23) :
    (unused H V).card ≠ 1 := by
  intro hc
  obtain ⟨p,hp⟩ := card_eq_one.mp hc
  have hu : p ∈ unused H V := by rw [hp]; simp
  obtain ⟨hs,h2⟩ := mem_powersetCard.mp (mem_filter.mp hu).1
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h2
  have hx := hs (mem_insert_self _ _)
  have he : V.erase x \ neighbors H V x = {y} := by
    ext z
    rw [h.unused_iff hx, hp, mem_singleton, mem_singleton]
    constructor
    · intro he
      have hz : y ∈ ({x,z} : Points) := by rw [he]; simp
      exact ((mem_insert.mp hz).resolve_left hxy.symm |> mem_singleton.mp).symm
    · rintro rfl; rfl
  have hd := h.unused_degree hx
  rw [hv,he,card_singleton] at hd
  omega

theorem System.upper23 (h : System V H) (hv : V.card = 23) : H.card ≤ 83 := by
  have he := h.pair_count
  rw [hv,show Nat.choose 23 2 = 253 by decide] at he
  have := h.not_one_unused hv
  omega

theorem System.range23 (h : System V H) (hv : V.card = 23)
    (hb : ∀ S ⊆ V, S.card = 17 → 28 ≤ (restrict H S).card) :
    79 ≤ H.card ∧ H.card ≤ 83 :=
  ⟨h.from_seventeen hv hb,h.upper23 hv⟩

def fullPoints (V : Points) (H : Family) := V.filter fun x => degree H x = 11

theorem System.full_count (h : System V H) (hv : V.card = 23) :
    3 * H.card ≤ 230 + (fullPoints V H).card := by
  have hb : ∑ x ∈ V, degree H x ≤ ∑ x ∈ V,
      (10 + if degree H x = 11 then 1 else 0) := by
    apply sum_le_sum
    intro x hx
    have hh := h.degree_bound hx
    rw [hv] at hh
    split <;> omega
  rw [h.degree_sum,sum_add_distrib,sum_const_nat (m := 10) (fun _ _ => rfl),
    hv, ← sum_filter, ← card_eq_sum_ones] at hb
  unfold fullPoints
  omega

theorem System.full_used (h : System V H) (hv : V.card = 23) (hx : x ∈ fullPoints V H)
    (hy : y ∈ V) (hne : y ≠ x) : ∃ t ∈ H, x ∈ t ∧ y ∈ t := by
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  apply (h.neighbor_iff hne).mp
  by_contra hn
  have hc := h.unused_degree hx
  have hp := card_pos.mpr (show (V.erase x \ neighbors H V x).Nonempty from
    ⟨y,mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,hy⟩,hn⟩⟩)
  rw [hv,hd] at hc
  omega

end A401266Lean
