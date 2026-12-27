import A404152Lean.Terminal
import A404152Lean.Clauses

/-! A row compares two disjoint sides of unequal sizes. A zero mask
means that no parity restriction has been supplied. -/
namespace A404152Lean.Cone
open Finset
variable {ι κ : Type}
  {f : κ → Row ι} {x : Point ι} {v : κ → ℤ} {a b mask : Finset κ}

def equation (f : κ → Row ι) (a b : Finset κ) : Row ι :=
  (∑ i ∈ a, f i) - ∑ i ∈ b, f i

theorem equation_apply (f : κ → Row ι) (a b : Finset κ) (x : Point ι) :
    equation f a b x = (∑ i ∈ a, f i x) - ∑ i ∈ b, f i x := by
  simp only [equation, LinearMap.sub_apply, LinearMap.sum_apply]

theorem equation_zero (r : Reads f x v) (j : Function.Injective v) (a b : Finset κ) :
    equation f a b x = 0 ↔ (a.image v).sum id = (b.image v).sum id := by
  rw [equation_apply, sub_eq_zero, sum_image j.injOn, sum_image j.injOn]
  unfold Reads at r
  simp only [r, id_eq, ← Int.cast_sum, Int.cast_inj]

def Compatible (mask : Finset κ) (v : κ → ℤ) : Prop :=
  mask = ∅ ∨ Pattern (· ∈ mask) v

variable [DecidableEq κ]

theorem odds_image (p : Pattern (· ∈ mask) v) (a : Finset κ) :
    odds (a.image v) = (a ∩ mask).image v := by
  ext z
  simp only [odds, mem_filter, mem_image, mem_inter]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,o⟩
    exact ⟨i,⟨hi,(p i).mpr (by omega)⟩,rfl⟩
  · rintro ⟨i,⟨hi,m⟩,rfl⟩
    have := (p i).mp m
    exact ⟨⟨i,hi,rfl⟩,by omega⟩

theorem mask_even (p : Compatible mask v) (j : Function.Injective v)
    (e : (a.image v).sum id = (b.image v).sum id) :
    ((a ∩ mask).card + (b ∩ mask).card) % 2 = 0 := by
  rcases p with rfl | pat
  · simp
  · simpa only [odds_image pat,card_image_of_injective _ j] using equal_parity e

/-- A nonnegative test vector on which every entry is one. -/
def ReadsOnes (f : κ → Row ι) : Prop := ∃ d, NN d ∧ ∀ i, f i d = 1

variable [DecidableEq ι]

def Negative (L : Row ι) : Prop := ∃ j, L (unit j) < 0

variable [Fintype ι]

omit [DecidableEq κ] in
theorem negative_of_zero (ones : ReadsOnes f) (p : Interior x) (lt : b.card < a.card)
    (e : equation f a b x = 0) : Negative (equation f a b) := by
  by_contra no
  have w : ∀ u ∈ initial ι, 0 ≤ equation f a b u := by
    rintro _ ⟨i,rfl⟩
    exact le_of_not_gt (fun h => no ⟨i,h⟩)
  have h := (initial_exact x).mpr (fun i => (p i).le)
  have z := weak_zero initial_valid.reg initial_valid.live h p e w
  obtain ⟨d,nd,one⟩ := ones
  have hd := ((initial_exact d).mpr nd).vanish z
  have eq : (a.card : ℚ) = b.card := by
    simpa [equation_apply,one,sub_eq_zero] using hd
  exact lt.ne (by exact_mod_cast eq.symm)

noncomputable def rows (f : κ → Row ι) (mask S : Finset κ) : Group ι := by
  classical
  exact S.powerset.toList.flatMap fun a =>
    (((S \ a).powerset.filter fun b => b.Nonempty ∧ b.card < a.card ∧
      ((a ∩ mask).card + (b ∩ mask).card) % 2 = 0 ∧ Negative (equation f a b)).toList.map
        (equation f a))

omit [Fintype ι] in
theorem mem_rows (L : Row ι) (S : Finset κ) :
    L ∈ rows f mask S ↔ ∃ a ⊆ S, ∃ b ⊆ S \ a, b.Nonempty ∧ b.card < a.card ∧
      ((a ∩ mask).card + (b ∩ mask).card) % 2 = 0 ∧ Negative (equation f a b) ∧
        equation f a b = L := by
  classical
  simp only [rows,List.mem_flatMap,List.mem_map,mem_toList,mem_filter,mem_powerset,and_assoc]

theorem rows_iff (ones : ReadsOnes f) (p : Interior x) (r : Reads f x v)
    (j : Function.Injective v) (m : Compatible mask v) (S : Finset κ) :
    (∃ L ∈ rows f mask S, L x = 0) ↔ Violation (S.image v) := by
  constructor
  · rintro ⟨L,h,z⟩
    obtain ⟨a,ha,b,hb,ne,lt,_,_,rfl⟩ := (mem_rows L S).mp h
    have e := (equation_zero r j a b).mp z
    refine ⟨a.image v,mem_powerset.mpr (image_mono v ha),b.image v,?_,image_nonempty.mpr ne,
      ?_,equal_parity e,e⟩
    · rw [← image_sdiff _ _ j]
      exact mem_powerset.mpr (image_mono v hb)
    · simpa only [card_image_of_injective _ j] using lt
  · rintro ⟨A,hA,B,hB,ne,lt,_,e⟩
    obtain ⟨a,ha,rfl⟩ := subset_image_iff.mp (mem_powerset.mp hA)
    rw [← image_sdiff _ _ j] at hB
    obtain ⟨b,hb,rfl⟩ := subset_image_iff.mp (mem_powerset.mp hB)
    rw [card_image_of_injective _ j,card_image_of_injective _ j] at lt
    have z := (equation_zero r j a b).mpr e
    exact ⟨_,(mem_rows _ S).mpr ⟨a,ha,b,hb,image_nonempty.mp ne,lt,
      mask_even m j e,negative_of_zero ones p lt z,rfl⟩,z⟩


noncomputable def encode (f : κ → Row ι) (mask : Finset κ)
    (supports : Finset (Finset κ)) : Groups ι := supports.toList.map (rows f mask)

theorem encode_iff (ones : ReadsOnes f) (p : Interior x) (r : Reads f x v)
    (j : Function.Injective v) (m : Compatible mask v) (supports : Finset (Finset κ)) :
    Models x (encode f mask supports) ↔ ∀ S ∈ supports, Violation (S.image v) := by
  constructor
  · intro h S i
    exact (rows_iff ones p r j m S).mp (h _ (List.mem_map.mpr ⟨S,mem_toList.mpr i,rfl⟩))
  · intro h c hc
    obtain ⟨S,i,rfl⟩ := List.mem_map.mp hc
    exact (rows_iff ones p r j m S).mpr (h _ (mem_toList.mp i))

variable [Fintype κ]

noncomputable def allGroups (f : κ → Row ι) (mask : Finset κ) (k : ℕ) :=
  encode f mask (univ.powersetCard k)

theorem allGroups_iff (ones : ReadsOnes f) (p : Interior x) (r : Reads f x v)
    (j : Function.Injective v) (m : Compatible mask v) (k : ℕ) :
    Models x (allGroups f mask k) ↔ Clauses (entries v) k := by
  rw [allGroups,encode_iff ones p r j m]
  constructor
  · intro h A i
    obtain ⟨s,c⟩ := mem_powersetCard.mp i
    obtain ⟨a,ha,rfl⟩ := subset_image_iff.mp s
    rw [card_image_of_injective _ j] at c
    exact h a (mem_powersetCard.mpr ⟨ha,c⟩)
  · intro h a i
    obtain ⟨s,c⟩ := mem_powersetCard.mp i
    exact h _ (mem_powersetCard.mpr ⟨image_mono v s,(card_image_of_injective _ j).trans c⟩)

end A404152Lean.Cone

