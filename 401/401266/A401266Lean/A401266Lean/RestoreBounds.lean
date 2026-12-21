import A401266Lean.RestorePoint

/-! Recovery of the previous restriction and the complete link, with its prescribed size. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

open RowSearch
open scoped Classical

noncomputable def targets (V : Points) (H : Family) (k : ℕ) : Family :=
  (V.powersetCard k).filter (Free H)

theorem mem_targets {k : ℕ} : T ∈ targets V H k ↔ T ⊆ V ∧ Free H T ∧ T.card = k := by
  simp only [targets,mem_filter,mem_powersetCard]
  exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩

namespace System
variable {M : Family} {k d : ℕ}

theorem restrict_self (h : System V H) : restrict H V = H := by
  ext t
  exact mem_restrict.trans ⟨And.left,fun ht => ⟨ht,h.inside _ ht⟩⟩

theorem restore_bound (h : System V H) (hx : x ∉ V)
    (hm : M ⊆ unused H V) (hd : (M : Set Points).PairwiseDisjoint id)
    (hb : alpha V H ≤ k) :
    alpha (insert x V) (restore H M x) ≤ k ↔ Hits (targets V H k) M := by
  have g := h.restore_system hx hm hd
  have he := h.restore_restrict (M := M) hx
  have ht := g.one_point_bound hx (k := k) (by rwa [he])
  rw [g.restrict_self,h.restore_row hx hm] at ht
  rw [ht]
  have free (t : Points) (hs : t ⊆ V) : Free (restore H M x) t ↔ Free H t := by
    rw [← free_restrict hs,he]
  constructor
  · intro hf t hh
    obtain ⟨hs,hf',hc⟩ := mem_targets.mp hh
    exact hf t hs ((free t hs).mpr hf') hc
  · intro hf t hs hft hc
    exact hf t (mem_targets.mpr ⟨hs,(free t hs).mp hft,hc⟩)

theorem restore_degree (h : System V H) (hx : x ∉ V)
    (hm : M ⊆ unused H V) (hd : (M : Set Points).PairwiseDisjoint id) :
    degree (restore H M x) x = M.card := by
  rw [← (h.restore_system hx hm hd).row_degree x,erase_insert hx,h.restore_row hx hm]

theorem restore_emitted (h : System V H) (hx : x ∉ V)
    (hb : alpha V H ≤ k) (b : Policy) (he : Emits b true (unused H V) (targets V H k) d M) :
    System (insert x V) (restore H M x) ∧ degree (restore H M x) x = d ∧
    alpha (insert x V) (restore H M x) ≤ k := by
  obtain ⟨⟨hm,hd,hh⟩,hc⟩ := (exact_iff b).mp he
  exact ⟨h.restore_system hx hm hd,(h.restore_degree hx hm hd).trans hc,
    (h.restore_bound hx hm hd hb).mpr hh⟩

theorem recover (h : System V H) (x : ℕ) :
    restore (restrict H (V.erase x)) (row H (V.erase x) x) x = H := by
  ext t
  constructor
  · intro ht
    rcases mem_union.mp ht with ho | hn
    · exact (mem_restrict.mp ho).1
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact (mem_row.mp hp).2.2
  · intro ht
    by_cases hx' : x ∈ t
    · exact mem_union_right _ (mem_image.mpr ⟨t.erase x,mem_row.mpr
        ⟨erase_subset_erase _ (h.inside _ ht),by rw [card_erase_of_mem hx',h.triple _ ht],
          by rwa [insert_erase hx']⟩,insert_erase hx'⟩)
    exact mem_union_left _ (mem_restrict.mpr ⟨ht,fun y hy =>
      mem_erase.mpr ⟨by rintro rfl; exact hx' hy,h.inside _ ht hy⟩⟩)

end System

end A401266Lean
