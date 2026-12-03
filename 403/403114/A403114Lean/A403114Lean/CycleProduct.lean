import A403114Lean.CycleFive
import A403114Lean.Counting
import A403114Lean.Certificates

namespace A403114

/-- The five-cycle contains no homogeneous triple. -/
theorem cycleFive_no_three : ∀ u v w : Fin 5,
    u≠v → u≠w → v≠w →
    ¬((cycleFive.Adj u v ∧ cycleFive.Adj u w ∧ cycleFive.Adj v w) ∨
      (¬cycleFive.Adj u v ∧ ¬cycleFive.Adj u w ∧ ¬cycleFive.Adj v w)) := by
  unfold cycleFive
  decide +kernel

theorem cycleFive_homogeneous_card_le_two (s : Finset (Fin 5))
    (h : Homogeneous cycleFive (s : Set (Fin 5))) : s.card ≤ 2 := by
  by_contra hcard
  have hgt : 2 < s.card := by omega
  obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := Finset.two_lt_card_iff.mp hgt
  apply cycleFive_no_three u v w huv huw hvw
  rcases h with h | h
  · exact Or.inl ⟨h hu hv huv,h hu hw huw,h hv hw hvw⟩
  · exact Or.inr ⟨h hu hv huv,h hu hw huw,h hv hw hvw⟩

/-- The lexicographic product C5[C5], with block and inner coordinates explicit. -/
def cycleProduct : SimpleGraph (Fin 5 × Fin 5) where
  Adj x y := (x.1=y.1 ∧ cycleFive.Adj x.2 y.2) ∨
    (x.1≠y.1 ∧ cycleFive.Adj x.1 y.1)
  symm _ _ h := h.elim
    (fun h => Or.inl ⟨h.1.symm,cycleFive.symm h.2⟩)
    (fun h => Or.inr ⟨Ne.symm h.1,cycleFive.symm h.2⟩)
  loopless x := by
    rintro (⟨_,h⟩ | ⟨h,_⟩)
    · exact cycleFive.loopless _ h
    · exact h rfl

instance : DecidableRel cycleProduct.Adj := fun _ _ =>
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

/-- A finite palette can be relabelled by Fin without changing its fibres. -/
theorem cochromaticNumber_le_palette {V C : Type*} [Fintype V] [Fintype C]
    (G : SimpleGraph V) (c : V → C)
    (hc : ∀ i, Homogeneous G {v | c v=i}) : cochromaticNumber G ≤ Fintype.card C := by
  classical
  let e := Fintype.equivFin C
  apply cochromaticNumber_le_of_colorable
  refine ⟨e ∘ c, fun j => ?_⟩
  change Homogeneous G {v | e (c v)=j}
  convert hc (e.symm j) using 1
  ext v
  exact e.apply_eq_iff_eq_symm_apply

/-- Every homogeneous partition of C5[C5] has at least eight parts.
Each block uses at least three colours; each colour meets at most two blocks. -/
theorem cycleProduct_colors_lower {k : ℕ} (h : Colorable cycleProduct k) : 8 ≤ k := by
  classical
  obtain ⟨c,hc⟩ := h
  let R : Fin 5 → Fin k → Prop := fun b i => ∃ x : Fin 5, c (b,x)=i
  have hlo (b : Fin 5) : 3 ≤ (Finset.univ.filter (R b)).card := by
    let palette := Finset.univ.image (fun x : Fin 5 => c (b,x))
    let d : Fin 5 → palette := fun x => ⟨c (b,x), by simp [palette]⟩
    have hd : ∀ i : palette, Homogeneous cycleFive {x | d x=i} := by
      intro i
      rcases hc i.val with h | h
      · left
        intro x hx y hy hne
        have hx' : c (b,x)=i.val := congrArg Subtype.val hx
        have hy' : c (b,y)=i.val := congrArg Subtype.val hy
        have he := h hx' hy' (fun heq => hne (congrArg Prod.snd heq))
        simpa [cycleProduct] using he
      · right
        intro x hx y hy hne
        have hx' : c (b,x)=i.val := congrArg Subtype.val hx
        have hy' : c (b,y)=i.val := congrArg Subtype.val hy
        have he := h hx' hy' (fun heq => hne (congrArg Prod.snd heq))
        simpa [cycleProduct] using he
    have hb := cycleFive_lower.trans (cochromaticNumber_le_palette cycleFive d hd)
    have heq : Finset.univ.filter (R b) = palette := by
      ext i
      simp [R,palette]
    simpa [heq] using hb
  have hup (i : Fin k) : (Finset.univ.filter (fun b => R b i)).card ≤ 2 := by
    apply cycleFive_homogeneous_card_le_two
    rcases hc i with h | h
    · left
      intro b hb d hd hne
      obtain ⟨x,hx⟩ : R b i := ((Finset.mem_filter (p := fun u : Fin 5 => R u i) (s := Finset.univ) (a := b)).mp hb).2
      obtain ⟨y,hy⟩ : R d i := ((Finset.mem_filter (p := fun u : Fin 5 => R u i) (s := Finset.univ) (a := d)).mp hd).2
      have he := h hx hy (fun heq => hne (congrArg Prod.fst heq))
      simpa [cycleProduct,hne] using he
    · right
      intro b hb d hd hne
      obtain ⟨x,hx⟩ : R b i := ((Finset.mem_filter (p := fun u : Fin 5 => R u i) (s := Finset.univ) (a := b)).mp hb).2
      obtain ⟨y,hy⟩ : R d i := ((Finset.mem_filter (p := fun u : Fin 5 => R u i) (s := Finset.univ) (a := d)).mp hd).2
      have he := h hx hy (fun heq => hne (congrArg Prod.fst heq))
      simpa [cycleProduct,hne] using he
  have hcount := incidence_bounds R hlo hup
  simp only [Fintype.card_fin] at hcount
  omega

theorem cycleProduct_lower : 8 ≤ cochromaticNumber cycleProduct :=
  cycleProduct_colors_lower (colorable_cochromaticNumber cycleProduct)

def cycleProduct_parts : Fin 8 → Finset (Fin 5 × Fin 5) := ![
  {(0,2),(0,3),(1,0),(1,1)},
  {(1,2),(1,3),(2,0),(2,1)},
  {(2,2),(2,3),(3,0),(3,1)},
  {(3,2),(3,3),(4,0),(4,1)},
  {(0,0),(0,1),(4,2),(4,3)},
  {(0,4),(1,4)},
  {(2,4),(3,4)},
  {(4,4)}]

/-- The explicit cover is checked by kernel reduction, not native evaluation. -/
theorem cycleProduct_cover_checked : coverB cycleProduct cycleProduct_parts = true := by
  decide +kernel

theorem cycleProduct_upper : cochromaticNumber cycleProduct ≤ 8 :=
  cochromaticNumber_le_of_coverB _ _ cycleProduct_cover_checked

theorem cycleProduct_cochromaticNumber : cochromaticNumber cycleProduct = 8 :=
  Nat.le_antisymm cycleProduct_upper cycleProduct_lower

theorem eight_le_a_twenty_five : 8 ≤ a 25 := by
  have h := cycleProduct_lower.trans (cochromaticNumber_le_a_card cycleProduct)
  simpa using h

end A403114
