import A401266Lean.CrossLabels

/-! Mixed triples are exactly hits on one of the two families of rows.
The second alternative tests labels of pairs on the first side. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

def Hit (H : Family) (T U : Points) : Prop :=
  ∃ x ∈ T, ∃ p ∈ row H U x, p ⊆ U

theorem hit_sdiff (h : System V H) (ht : T ∈ H) {S W : Points}
    (hs : T ⊆ S ∪ W) (hc : (T \ W).card = 1) : Hit H S W := by
  obtain ⟨z,hz⟩ := card_eq_one.mp hc
  have he : z ∈ T \ W := by rw [hz]; simp
  obtain ⟨hzT,hn⟩ := mem_sdiff.mp he
  have hw : T.erase z ⊆ W := by
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    by_contra hny
    have hm := mem_sdiff.mpr ⟨hy,hny⟩
    rw [hz] at hm
    exact hne (mem_singleton.mp hm)
  exact ⟨z,(mem_union.mp (hs hzT)).resolve_right hn,T.erase z,mem_row.mpr
    ⟨hw,by rw [card_erase_of_mem hzT,h.triple _ ht],by rwa [insert_erase hzT]⟩,hw⟩

theorem Hit.blocks (hit : Hit H T U) : ¬Free H (T ∪ U) := by
  obtain ⟨x,hx,p,hp,hs⟩ := hit
  exact fun hf => hf _ (mem_row.mp hp).2.2
    (insert_subset (mem_union_left _ hx) (hs.trans subset_union_right))

theorem System.mixed_iff (h : System V H) (ht : Free H T) (hu : Free H U) :
    ¬ Free H (T ∪ U) ↔ Hit H T U ∨ Hit H U T := by
  constructor
  · intro hn
    unfold Free at hn
    push Not at hn
    obtain ⟨e,he,hs⟩ := hn
    have pt : 0 < (e \ T).card := card_pos.mpr (sdiff_nonempty.mpr (ht e he))
    have pu : 0 < (e \ U).card := card_pos.mpr (sdiff_nonempty.mpr (hu e he))
    have le : e \ T ⊆ e ∩ U := by
      intro y hy
      obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
      exact mem_inter.mpr ⟨hy,(mem_union.mp (hs hy)).resolve_left hn⟩
    have := card_le_card le
    have := card_sdiff_add_card_inter e U
    have := h.triple e he
    by_cases hc : (e \ U).card = 1
    · exact Or.inl (hit_sdiff h he hs hc)
    · exact Or.inr (hit_sdiff h he (by rwa [union_comm]) (by omega))
  · rintro (hh|hh)
    · exact hh.blocks
    · rw [union_comm]; exact hh.blocks

theorem System.mixed_required (h : System V H) (ht : Free H T) (hu : Free H U)
    (htv : T ⊆ V) (huv : U ⊆ V) (hd : Disjoint T U)
    (ha : alpha V H < T.card + U.card) : Hit H T U ∨ Hit H U T := by
  apply (h.mixed_iff ht hu).mp
  intro hf
  have hl := le_alpha (union_subset htv huv) hf
  rw [card_union_of_disjoint hd] at hl
  exact ha.not_ge hl

end A401266Lean
