import A403799Lean.Definitions

/-! A repeated pair consumes the entire allowance of one lost colour. -/
namespace A403799
open Finset
variable {n k : ℕ} {c : Coloring n k} {s e f g h : Finset (Fin n)}

theorem erase_injective (hc : Valid c) (hs : s.card = 4)
    (he : e ∈ edges s) (hf : f ∈ edges s) (hef : e ≠ f) (eq : c e = c f) :
    Set.InjOn c ↑((edges s).erase e) := by
  have hi : ((edges s).erase e).image c = (edges s).image c := by
    refine Subset.antisymm (image_mono c (erase_subset _ _)) ?_
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    by_cases h : a = e
    · subst a
      exact mem_image.mpr ⟨f,mem_erase.mpr ⟨Ne.symm hef,hf⟩,eq.symm⟩
    · exact mem_image.mpr ⟨a,mem_erase.mpr ⟨h,ha⟩,rfl⟩
  apply card_image_iff.mp
  apply le_antisymm card_image_le
  rw [hi,card_erase_of_mem he,edges,card_powersetCard,hs]
  exact hc s hs

theorem repeat_unique (hc : Valid c) (hs : s.card = 4)
    (he : e ∈ edges s) (hf : f ∈ edges s) (hg : g ∈ edges s) (hh : h ∈ edges s)
    (hef : e ≠ f) (hgh : g ≠ h) (eq : c e = c f) (eq' : c g = c h) :
    (g = e ∧ h = f) ∨ (g = f ∧ h = e) := by
  have p : g = e ∨ h = e := by
    by_contra! hn
    exact hgh (erase_injective hc hs he hf hef eq
      (mem_erase.mpr ⟨hn.1,hg⟩) (mem_erase.mpr ⟨hn.2,hh⟩) eq')
  have q : g = f ∨ h = f := by
    by_contra! hn
    exact hgh (erase_injective hc hs hf he hef.symm eq.symm
      (mem_erase.mpr ⟨hn.1,hg⟩) (mem_erase.mpr ⟨hn.2,hh⟩) eq')
  grind

theorem extend_four (hn : 4 ≤ n) (hs : s.card ≤ 4) :
    ∃ t : Finset (Fin n), s ⊆ t ∧ t.card = 4 := by
  obtain ⟨t,ht,_,ht'⟩ := exists_subsuperset_card_eq (subset_univ s) hs
    (show 4 ≤ (univ : Finset (Fin n)).card by simpa)
  exact ⟨t,ht,ht'⟩

/-- A set of two equally coloured edges, represented without an ordering. -/
def Repeat (c : Coloring n k) (s : Finset (Fin n)) (p : Finset (Finset (Fin n))) : Prop :=
  ∃ e ∈ edges s, ∃ f ∈ edges s, e ≠ f ∧ c e = c f ∧ p = {e,f}

theorem Repeat.mono {p} (hp : Repeat c s p) (hst : s ⊆ g) : Repeat c g p := by
  obtain ⟨a,ha,b,hb,hab,eq,rfl⟩ := hp
  exact ⟨a,powersetCard_mono hst ha,b,powersetCard_mono hst hb,hab,eq,rfl⟩

theorem unique_on_small (hn : 4 ≤ n) (hc : Valid c) (hs : s.card ≤ 4)
    {p q} (hp : Repeat c s p) (hq : Repeat c s q) : p = q := by
  obtain ⟨t,hst,ht⟩ := extend_four hn hs
  obtain ⟨a,ha,b,hb,hab,eq,rfl⟩ := hp.mono hst
  obtain ⟨u,hu,v,hv,huv,eq',rfl⟩ := hq.mono hst
  rcases repeat_unique hc ht ha hb hu hv hab huv eq eq' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact pair_comm _ _

end A403799
