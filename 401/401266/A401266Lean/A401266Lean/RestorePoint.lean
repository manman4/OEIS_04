import A401266Lean.RowOptions

/-! Lift a matching of unused pairs to the triples through a new point. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {M : Family}

def restore (H M : Family) (x : ℕ) : Family := H ∪ M.image (insert x)

namespace System
variable (h : System V H) (hx : x ∉ V) (hm : M ⊆ unused H V)
include h hx

theorem old_new (hp : T ∈ unused H V) (ht : U ∈ H) :
    (U ∩ insert x T).card ≤ 1 := by
  have hsub : U ∩ insert x T ⊆ T := by
    intro z hz
    obtain ⟨hu,hi⟩ := mem_inter.mp hz
    exact (mem_insert.mp hi).resolve_left (by rintro rfl; exact hx (h.inside _ ht hu))
  have hne : ¬T ⊆ U ∩ insert x T := fun hs =>
    (mem_filter.mp hp).2 U ht (hs.trans inter_subset_left)
  have lt := card_lt_card (show U ∩ insert x T ⊂ T from ⟨hsub,hne⟩)
  rw [(mem_powersetCard.mp (mem_filter.mp hp).1).2] at lt
  omega

include hm

theorem restore_system (hd : (M : Set Points).PairwiseDisjoint id) :
    System (insert x V) (restore H M x) := by
  have info (p : Points) (hp : p ∈ M) := mem_powersetCard.mp (mem_filter.mp (hm hp)).1
  constructor
  · intro t ht
    rcases mem_union.mp ht with hu | hu
    · exact (h.inside t hu).trans (subset_insert _ _)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    exact insert_subset_insert _ (info p hp).1
  · intro t ht
    rcases mem_union.mp ht with hu | hu
    · exact h.triple t hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    rw [card_insert_of_notMem (fun hm => hx ((info p hp).1 hm)),(info p hp).2]
  · intro t ht u hu hne
    rcases mem_union.mp ht with ht | ht <;> rcases mem_union.mp hu with hu | hu
    · exact h.linear t ht u hu hne
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
      exact h.old_new hx (hm hp) ht
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      rw [inter_comm]
      exact h.old_new hx (hm hp) hu
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
      have sep : Disjoint p q := hd hp hq (fun e => hne (e ▸ rfl))
      have sub : insert x p ∩ insert x q ⊆ {x} := by
        intro z hz
        obtain ⟨h1,h2⟩ := mem_inter.mp hz
        apply mem_singleton.mpr
        by_contra ne
        exact disjoint_left.mp sep ((mem_insert.mp h1).resolve_left ne)
          ((mem_insert.mp h2).resolve_left ne)
      exact (card_le_card sub).trans (card_singleton _).le

theorem restore_row : row (restore H M x) V x = M := by
  ext p
  rw [mem_row]
  constructor
  · rintro ⟨hp,_,ht⟩
    rcases mem_union.mp ht with ho | hn
    · exact (hx (h.inside _ ho (mem_insert_self _ _))).elim
    obtain ⟨q,hq,he⟩ := mem_image.mp hn
    have hh : x ∉ q := fun hz => hx ((mem_powersetCard.mp (mem_filter.mp (hm hq)).1).1 hz)
    have nh : x ∉ p := fun hz => hx (hp hz)
    have eq : q = p := by simpa [hh,nh] using congrArg (fun s : Points => s.erase x) he
    exact eq ▸ hq
  · intro hp
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_filter.mp (hm hp)).1
    exact ⟨hs,hc,mem_union_right _ (mem_image_of_mem _ hp)⟩

omit hm in
theorem restore_restrict : restrict (restore H M x) V = H := by
  ext p
  rw [mem_restrict]
  constructor
  · rintro ⟨hp,hs⟩
    rcases mem_union.mp hp with ho | hn
    · exact ho
    obtain ⟨q,_,rfl⟩ := mem_image.mp hn
    exact (hx (hs (mem_insert_self _ _))).elim
  · exact fun hp => ⟨mem_union_left _ hp,h.inside _ hp⟩

end System

end A401266Lean
