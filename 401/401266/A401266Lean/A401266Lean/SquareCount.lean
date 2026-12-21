import A401266Lean.LeaveEdges

/-! Count the missing pairs in any subset by orienting them across the two sides of the square. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

theorem System.square_count (h : System V H) {A B : Points}
    (hs : T ⊆ V) (dis : Disjoint A B) (eq : A ∪ B = deficient23 V H)
    (left : ∀ x ∈ A, missingPartners V H x = B)
    (right : ∀ x ∈ B, missingPartners V H x = A)
    (empty : ∀ x ∈ fullPoints V H, missingPartners V H x = ∅) :
    (unused H T).card = (T ∩ A).card * (T ∩ B).card := by
  let F := fun x : ℕ => (T ∩ B).image fun y => ({x,y} : Points)
  have apart := disjoint_left.mp dis
  have uniq {x y a b : ℕ} (ha : a ∈ A) (hy : y ∈ B)
      (e : ({x,y} : Points) = {a,b}) : a = x := by
    have ha' : a ∈ ({x,y} : Points) := by rw [e]; simp
    exact (mem_insert.mp ha').resolve_right (fun hy' => apart ha (mem_singleton.mp hy' ▸ hy))
  have sep : (↑(T ∩ A) : Set ℕ).PairwiseDisjoint F := by
    intro x hx a ha hn
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    obtain ⟨b,_,e⟩ := mem_image.mp hq
    exact hn (uniq (mem_inter.mp ha).2 (mem_inter.mp hy).2 e.symm).symm
  have eu : unused H T = (T ∩ A).biUnion F := by
    ext p
    constructor
    · intro hp
      obtain ⟨sp,cp⟩ := mem_powersetCard.mp (mem_filter.mp hp).1
      obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp cp
      have hx := sp (mem_insert_self _ _)
      have hy := sp (mem_insert_of_mem (mem_singleton_self _))
      have hm : y ∈ missingPartners V H x := (h.unused_iff (hs hx)).mpr
        (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sp.trans hs,cp⟩,(mem_filter.mp hp).2⟩)
      have hq : x ∈ A ∪ B := by
        rw [eq]
        refine mem_sdiff.mpr ⟨hs hx,fun hf => ?_⟩
        rw [empty x hf] at hm
        exact notMem_empty _ hm
      rcases mem_union.mp hq with xa|xb
      · rw [left x xa] at hm
        exact mem_biUnion.mpr ⟨x,mem_inter.mpr ⟨hx,xa⟩,mem_image.mpr ⟨y,mem_inter.mpr ⟨hy,hm⟩,rfl⟩⟩
      · rw [right x xb] at hm
        exact mem_biUnion.mpr ⟨y,mem_inter.mpr ⟨hy,hm⟩,mem_image.mpr ⟨x,mem_inter.mpr ⟨hx,xb⟩,pair_comm _ _⟩⟩
    · intro hp
      obtain ⟨x,hx,himg⟩ := mem_biUnion.mp hp
      obtain ⟨y,hy,rfl⟩ := mem_image.mp himg
      obtain ⟨tx,xa⟩ := mem_inter.mp hx
      obtain ⟨ty,yb⟩ := mem_inter.mp hy
      have hm : y ∈ missingPartners V H x := by rwa [left x xa]
      obtain ⟨pp,hn⟩ := mem_filter.mp ((h.unused_iff (hs tx)).mp hm)
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset tx (singleton_subset_iff.mpr ty),
        (mem_powersetCard.mp pp).2⟩,hn⟩
  rw [eu,card_biUnion sep]
  apply sum_const_nat
  intro x hx
  apply card_image_of_injOn
  intro y hy z _ e
  change ({x,y} : Points) = {x,z} at e
  have hy' : y ∈ ({x,z} : Points) := by rw [← e]; simp
  exact mem_singleton.mp ((mem_insert.mp hy').resolve_left fun e' =>
    apart (mem_inter.mp hx).2 (e' ▸ (mem_inter.mp hy).2))

end A401266Lean
