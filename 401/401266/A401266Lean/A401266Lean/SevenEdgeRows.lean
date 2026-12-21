import A401266Lean.PairAll
import A401266Lean.ShortRows

/-! The seven-edge rows on fifteen points have a unique hole. Keeping its index and a common injective edge encoding preserves every required row when grouping by that hole. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LeastMatching
open RowSearch
variable {D M : Family} {b : Policy}

def FixedHole (V : Points) (H D : Family) (x : ℕ) (M : Family) : Prop :=
  x ∈ V ∧ PairAll (unused H V) (V.erase x) M ∧ Hits D M

theorem fixed_iff :
    FixedHole V H D x M ↔ Feasible (unused H V) D M ∧ x ∈ V ∧ M.biUnion id = V.erase x := by
  constructor
  · rintro ⟨hx,t,hit⟩
    obtain ⟨v,eq⟩ := t.sound
    obtain ⟨s,sep,_⟩ := v.sound
    exact ⟨⟨s.trans (filter_subset _ _),sep,hit⟩,hx,eq⟩
  · rintro ⟨⟨s,sep,hit⟩,hx,eq⟩
    refine ⟨hx,perfect ⟨?_,?_,sep⟩ eq s,hit⟩
    · intro p hp z hz
      rw [← eq]
      exact mem_biUnion.mpr ⟨p,hp,hz⟩
    · exact fun _ hp => (mem_powersetCard.mp (mem_filter.mp (s hp)).1).2

theorem split_seven (hv : V.card = 15) (p : Policy) :
    Emits p true (unused H V) D 7 M ↔ ∃! x, FixedHole V H D x M := by
  have support (f : Feasible (unused H V) D M) : PairsOn V M :=
    ⟨fun _ hp => (mem_powersetCard.mp (mem_filter.mp (f.1 hp)).1).1,
      fun _ hp => (mem_powersetCard.mp (mem_filter.mp (f.1 hp)).1).2,f.2.1⟩
  rw [exact_iff]
  constructor
  · rintro ⟨f,sz⟩
    have m := support f
    obtain ⟨x,miss⟩ := card_eq_one.mp (show (V \ M.biUnion id).card = 1 by
      rw [card_sdiff_of_subset m.union_sub,m.union_card,hv,sz])
    have hx : x ∈ V \ M.biUnion id := by rw [miss]; simp
    have eq : M.biUnion id = V.erase x := by
      ext z
      constructor
      · intro hz
        exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hx).2 (e ▸ hz),m.union_sub hz⟩
      · intro hz
        obtain ⟨ne,mz⟩ := mem_erase.mp hz
        by_contra no
        exact ne (mem_singleton.mp (miss ▸ (mem_sdiff.mpr ⟨mz,no⟩ : z ∈ V \ M.biUnion id)))
    refine ⟨x,fixed_iff.mpr ⟨f,(mem_sdiff.mp hx).1,eq⟩,?_⟩
    intro y t
    obtain ⟨_,hy,out⟩ := fixed_iff.mp t
    have ym : y ∈ V \ M.biUnion id := mem_sdiff.mpr ⟨hy,by rw [out]; simp⟩
    rw [miss] at ym
    exact mem_singleton.mp ym
  · rintro ⟨x,t,_⟩
    obtain ⟨f,hx,eq⟩ := fixed_iff.mp t
    have cnt := (support f).union_card
    rw [eq,card_erase_of_mem hx,hv] at cnt
    exact ⟨f,by omega⟩

def sizes (m n : ℕ) : Prop := n = 7 ∨ (m = 16 ∧ n = 6)

theorem shared (hv : V.card = 15) (b p : Policy) :
    (Every b (unused H V) (targets V H 8) (V.card / 2) M ∧ sizes H.card M.card) ↔
    ((∃! x, FixedHole V H (targets V H 8) x M) ∨
     (H.card = 16 ∧ Emits p true (unused H V) (targets V H 8) 6 M)) := by
  rw [every_capacity,← split_seven hv p,exact_iff,exact_iff]
  unfold sizes
  tauto

theorem same_code {N : Family} {code : Points → ℕ}
    (inj : Set.InjOn code (unused H V)) (u : FixedHole V H D x M) (v : FixedHole V H D y N)
    (eq : M.image code = N.image code) : M = N ∧ x = y := by
  obtain ⟨f,hx,m⟩ := fixed_iff.mp u
  obtain ⟨g,_,n⟩ := fixed_iff.mp v
  have es : M = N := by
    ext p
    constructor
    · intro hp
      have mem := mem_image_of_mem code hp
      rw [eq] at mem
      obtain ⟨q,hq,e⟩ := mem_image.mp mem
      exact inj (g.1 hq) (f.1 hp) e ▸ hq
    · intro hp
      have mem := mem_image_of_mem code hp
      rw [← eq] at mem
      obtain ⟨q,hq,e⟩ := mem_image.mp mem
      exact inj (f.1 hq) (g.1 hp) e ▸ hq
  refine ⟨es,?_⟩
  by_contra ne
  have mem : x ∈ V.erase y := mem_erase.mpr ⟨ne,hx⟩
  rw [← n,← es,m] at mem
  exact notMem_erase _ _ mem

end LeastMatching

end A401266Lean
