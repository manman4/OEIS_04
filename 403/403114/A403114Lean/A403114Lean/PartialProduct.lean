import A403114Lean.CycleProduct

namespace A403114

/-- The block demand need not be constant in the incidence count. -/
theorem weighted_incidence_bounds {B C : Type*} [Fintype B] [Fintype C]
    (R : B → C → Prop) [DecidableRel R] (r : B → ℕ) {q : ℕ}
    (hlow : ∀ b, r b ≤ (Finset.univ.filter (R b)).card)
    (hupp : ∀ c, (Finset.univ.filter (fun b => R b c)).card ≤ q) :
    (∑ b, r b) ≤ Fintype.card C * q := by
  classical
  calc
    (∑ b, r b) ≤ ∑ b, (Finset.univ.filter (R b)).card :=
      Finset.sum_le_sum (fun b _ => hlow b)
    _ = ∑ c, (Finset.univ.filter (fun b => R b c)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ _ : C, q := Finset.sum_le_sum (fun c _ => hupp c)
    _ = Fintype.card C*q := by simp

/-- Four full C5 blocks and one vertex in the fifth block of C5[C5]. -/
def partialProductVertex : (Fin 4 × Fin 5) ⊕ Unit → Fin 5 × Fin 5
  | .inl (b,x) => (b.castSucc,x)
  | .inr _ => (4,0)

def partialProduct : SimpleGraph ((Fin 4 × Fin 5) ⊕ Unit) :=
  cycleProduct.comap partialProductVertex

/-- Any induced part of C5[C5] has at most two outer blocks in each homogeneous
colour class, irrespective of how many vertices that class uses in a block. -/
theorem cycleProduct_class_blocks_le_two {V : Type*} [Fintype V]
    (f : V → Fin 5 × Fin 5) {k : ℕ} (c : V → Fin k)
    (hc : ∀ i, Homogeneous (cycleProduct.comap f) {v | c v=i}) (i : Fin k) :
    (Finset.univ.filter (fun b : Fin 5 => ∃ v, (f v).1=b ∧ c v=i)).card ≤ 2 := by
  classical
  apply cycleFive_homogeneous_card_le_two
  rcases hc i with h | h
  · left
    intro b hb d hd hne
    obtain ⟨v,hv,hvi⟩ := ((Finset.mem_filter (p := fun b : Fin 5 => ∃ v, (f v).1=b ∧ c v=i) (s := Finset.univ) (a := b)).mp hb).2
    obtain ⟨w,hw,hwi⟩ := ((Finset.mem_filter (p := fun b : Fin 5 => ∃ v, (f v).1=b ∧ c v=i) (s := Finset.univ) (a := d)).mp hd).2
    have hvw : v ≠ w := by intro he; subst w; exact hne (hv.symm.trans hw)
    have hh := h hvi hwi hvw
    change cycleProduct.Adj (f v) (f w) at hh
    have hbd : (f v).1 ≠ (f w).1 := by simpa [hv,hw] using hne
    rcases hh with hh | hh
    · exact False.elim (hbd hh.1)
    · simpa only [hv,hw] using hh.2
  · right
    intro b hb d hd hne hbd
    obtain ⟨v,hv,hvi⟩ := ((Finset.mem_filter (p := fun b : Fin 5 => ∃ v, (f v).1=b ∧ c v=i) (s := Finset.univ) (a := b)).mp hb).2
    obtain ⟨w,hw,hwi⟩ := ((Finset.mem_filter (p := fun b : Fin 5 => ∃ v, (f v).1=b ∧ c v=i) (s := Finset.univ) (a := d)).mp hd).2
    have hvw : v ≠ w := by intro he; subst w; exact hne (hv.symm.trans hw)
    apply h hvi hwi hvw
    change cycleProduct.Adj (f v) (f w)
    exact Or.inr ⟨by simpa [hv,hw] using hne, by simpa [hv,hw] using hbd⟩

/-- Four full blocks demand three colours each and the fifth demands one;
each colour can serve at most two blocks. Thus at least seven colours are needed. -/
theorem partialProduct_colors_lower {k : ℕ} (h : Colorable partialProduct k) : 7 ≤ k := by
  classical
  obtain ⟨c,hc⟩ := h
  let R : Fin 5 → Fin k → Prop := fun b i =>
    ∃ v, (partialProductVertex v).1=b ∧ c v=i
  let demand : Fin 5 → ℕ := fun b => if b=4 then 1 else 3
  have hlo (b : Fin 5) : demand b ≤ (Finset.univ.filter (R b)).card := by
    by_cases hb : b=4
    · subst b
      have hm : c (.inr ()) ∈ Finset.univ.filter (R 4) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨.inr (),rfl,rfl⟩⟩
      simpa [demand] using Finset.card_pos.mpr ⟨_,hm⟩
    · have hb4 : b.val < 4 := by have := b.isLt; simp only [Fin.ext_iff] at hb; omega
      let b' : Fin 4 := ⟨b.val,hb4⟩
      let palette := Finset.univ.image (fun x : Fin 5 => c (.inl (b',x)))
      let d : Fin 5 → palette := fun x => ⟨c (.inl (b',x)), by simp [palette]⟩
      have hd : ∀ i : palette, Homogeneous cycleFive {x | d x=i} := by
        intro i
        rcases hc i.val with h | h
        · left
          intro x hx y hy hne
          have hx' : c (.inl (b',x))=i.val := congrArg Subtype.val hx
          have hy' : c (.inl (b',y))=i.val := congrArg Subtype.val hy
          have he := h hx' hy' (by intro he; cases he; exact hne rfl)
          simpa [partialProduct,partialProductVertex,cycleProduct] using he
        · right
          intro x hx y hy hne
          have hx' : c (.inl (b',x))=i.val := congrArg Subtype.val hx
          have hy' : c (.inl (b',y))=i.val := congrArg Subtype.val hy
          have he := h hx' hy' (by intro he; cases he; exact hne rfl)
          simpa [partialProduct,partialProductVertex,cycleProduct] using he
      have hpal := cycleFive_lower.trans (cochromaticNumber_le_palette cycleFive d hd)
      have hsub : palette ⊆ Finset.univ.filter (R b) := by
        intro i hi
        obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨.inl (b',x),by
          apply Fin.ext
          rfl,rfl⟩⟩
      have hcard := Finset.card_le_card hsub
      have hpal' : 3 ≤ palette.card := by simpa using hpal
      simpa [demand,hb] using hpal'.trans hcard
  have hu := cycleProduct_class_blocks_le_two partialProductVertex c hc
  have hcount := weighted_incidence_bounds R demand hlo hu
  have heq : (∑ b : Fin 5, demand b)=13 := by decide +kernel
  rw [heq] at hcount
  simp only [Fintype.card_fin] at hcount
  omega

theorem partialProduct_lower : 7 ≤ cochromaticNumber partialProduct :=
  partialProduct_colors_lower (colorable_cochromaticNumber partialProduct)

theorem seven_le_a_twenty_one : 7 ≤ a 21 := by
  have h := partialProduct_lower.trans (cochromaticNumber_le_a_card partialProduct)
  simpa using h

instance : DecidableRel partialProduct.Adj := fun _ _ =>
  inferInstanceAs (Decidable (cycleProduct.Adj _ _))

/-- Restricting the product's explicit cover gives seven homogeneous parts. -/
def partialProduct_parts : Fin 7 → Finset ((Fin 4 × Fin 5) ⊕ Unit) := ![
  {.inl (0,2),.inl (0,3),.inl (1,0),.inl (1,1)},
  {.inl (1,2),.inl (1,3),.inl (2,0),.inl (2,1)},
  {.inl (2,2),.inl (2,3),.inl (3,0),.inl (3,1)},
  {.inl (3,2),.inl (3,3),.inr ()},
  {.inl (0,0),.inl (0,1)},
  {.inl (0,4),.inl (1,4)},
  {.inl (2,4),.inl (3,4)}]

theorem partialProduct_cover_checked : coverB partialProduct partialProduct_parts = true := by
  decide +kernel

theorem partialProduct_cochromaticNumber : cochromaticNumber partialProduct = 7 :=
  Nat.le_antisymm (cochromaticNumber_le_of_coverB _ _ partialProduct_cover_checked)
    partialProduct_lower

end A403114
