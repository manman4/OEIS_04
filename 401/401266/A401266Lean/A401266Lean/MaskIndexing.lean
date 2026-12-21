import A401266Lean.IndexMasks

/-! An injective assignment of objects to positions handles points, pairs and independent subsets uniformly. Counting set bits can be split into two words. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace IndexMasks
variable {α : Type} [DecidableEq α] {code : α → ℕ} {A B : Finset α}

def encode (code : α → ℕ) (A : Finset α) := mask (A.image code)

theorem set_ops (inj : Function.Injective code) (A B : Finset α) :
    encode code (A ∩ B) = encode code A &&& encode code B ∧
    encode code (A ∪ B) = encode code A ||| encode code B ∧
    (encode code A &&& encode code B = encode code A ↔ A ⊆ B) ∧
    (encode code A &&& encode code B = 0 ↔ Disjoint A B) := by
  have eq : encode code (A ∩ B) = encode code A &&& encode code B := by
    rw [encode,image_inter A B inj,intersection]; rfl
  have one : Function.Injective (encode code) := fun _ _ h =>
    (image_injective inj) (injective h)
  refine ⟨eq,by rw [encode,image_union,union]; rfl,?_,?_⟩
  · rw [← eq,one.eq_iff,inter_eq_left]
  · have em : encode code ∅ = 0 := by simp [encode,mask]
    rw [← eq,← em,one.eq_iff,disjoint_iff_inter_eq_empty]

omit [DecidableEq α] in
theorem count (inj : Set.InjOn code A) (bound : ∀ a ∈ A, code a < x) :
    encode code A < 2^x ∧ ((range x).filter fun i => (encode code A).testBit i).card = A.card := by
  have sub : A.image code ⊆ range x := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (bound a ha)
  exact ⟨fits sub,by rw [encode,decode sub,card_image_of_injOn inj]⟩

theorem local_ops (inj : Set.InjOn code (A ∪ B : Finset α)) :
    encode code (A ∩ B) = encode code A &&& encode code B ∧
    encode code (A ∪ B) = encode code A ||| encode code B ∧
    (encode code A &&& encode code B = encode code A ↔ A ⊆ B) := by
  have eq : (A ∩ B).image code = A.image code ∩ B.image code := by
    ext i
    constructor
    · intro m
      obtain ⟨a,ha,rfl⟩ := mem_image.mp m
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp ha).1,
        mem_image_of_mem _ (mem_inter.mp ha).2⟩
    · intro m
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_inter.mp m).1
      obtain ⟨b,hb,same⟩ := mem_image.mp (mem_inter.mp m).2
      have e := inj (mem_union_right _ hb) (mem_union_left _ ha) same
      exact mem_image_of_mem _ (mem_inter.mpr ⟨ha,e ▸ hb⟩)
  refine ⟨by rw [encode,eq,intersection]; rfl,by rw [encode,image_union,union]; rfl,?_⟩
  unfold encode
  rw [← intersection,injective.eq_iff,inter_eq_left]
  constructor
  · intro sub a ha
    obtain ⟨b,hb,same⟩ := mem_image.mp (sub (mem_image_of_mem _ ha))
    exact inj (mem_union_right _ hb) (mem_union_left _ ha) same ▸ hb
  · exact fun sub => image_mono code sub

theorem words (sub : T ⊆ range 128) :
    ((range 64).filter fun i => (mask T).testBit i).card +
    ((range 64).filter fun i => (mask T >>> 64).testBit i).card = T.card := by
  have eq : ((range 64).filter fun i => (mask T).testBit i) = T ∩ range 64 := by
    ext i; simp [read,and_comm]
  have hi : (((range 64).filter fun i => (mask T >>> 64).testBit i).image
      (fun i => 64+i)) = T \ range 64 := by
    ext i
    simp only [mem_image,mem_filter,mem_range,Nat.testBit_shiftRight,read,decide_eq_true_eq,mem_sdiff]
    constructor
    · rintro ⟨j,⟨_,m⟩,rfl⟩; exact ⟨m,by omega⟩
    · rintro ⟨m,ge⟩
      have := mem_range.mp (sub m)
      have e : 64+(i-64) = i := by omega
      exact ⟨i-64,⟨by omega,by rwa [e]⟩,e⟩
  rw [eq,← card_image_of_injective ((range 64).filter fun i => (mask T >>> 64).testBit i) (show Function.Injective (fun i : ℕ => 64+i) from
    fun _ _ e => Nat.add_left_cancel e),hi]
  exact card_inter_add_card_sdiff _ _

theorem byte_bit (i : ℕ) : 8 * (i / 8) + (i % 8) = i ∧ i % 8 < 8 := by omega

end IndexMasks

end A401266Lean
