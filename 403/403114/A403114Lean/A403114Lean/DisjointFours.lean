import A403114Lean.CrossEdgeModel

/-! Express the induced-complement restriction using disjoint vertex sets
in the original graph, as required by the clausal exclusion conditions. -/
namespace A403114

/-- Moving a finite set into an induced graph does not change homogeneity. -/
theorem homogeneous_subtype_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (p : Set V) [DecidablePred (fun v => v ∈ p)] (t : Finset V) (ht : ∀ v ∈ t, v ∈ p) :
    Homogeneous (G.induce p) (t.subtype (fun v => v ∈ p) : Set p) ↔
      Homogeneous G (t : Set V) := by
  constructor
  · intro h
    have hi := homogeneous_image_comap G (Subtype.val : p → V)
      (t.subtype (fun v => v ∈ p)) h
    have heq : (t.subtype (fun v => v ∈ p)).image Subtype.val = t := by
      ext v
      simp only [Finset.mem_image, Finset.mem_subtype]
      exact ⟨fun ⟨u, hu, he⟩ => he ▸ hu, fun hv => ⟨⟨v, ht v hv⟩, hv, rfl⟩⟩
    rwa [heq] at hi
  · rintro (hc | hi)
    · left
      intro v hv w hw hne
      exact hc (Finset.mem_subtype.mp hv) (Finset.mem_subtype.mp hw)
        (fun h => hne (Subtype.ext h))
    · right
      intro v hv w hw hne
      exact hi (Finset.mem_subtype.mp hv) (Finset.mem_subtype.mp hw)
        (fun h => hne (Subtype.ext h))

/-- The two presentations exclude exactly the same pairs of homogeneous four-sets. -/
theorem noDisjointHomogeneousFours_iff (G : SimpleGraph (Fin 20)) :
    NoDisjointHomogeneousFours G ↔
      ∀ s t : Finset (Fin 20), s.card = 4 → t.card = 4 → Disjoint s t →
        ¬(Homogeneous G (s : Set (Fin 20)) ∧ Homogeneous G (t : Set (Fin 20))) := by
  classical
  constructor
  · intro h s t hs ht hd ⟨hhs, hht⟩
    let p := (s : Set (Fin 20))ᶜ
    have hmem : ∀ v ∈ t, v ∈ p := by
      intro v hv
      exact fun hvs => Finset.disjoint_left.mp hd hvs hv
    have hcard : (t.subtype (fun v => v ∈ p)).card = 4 := by
      rw [Finset.card_subtype, Finset.filter_eq_self.mpr hmem, ht]
    exact h s hs hhs (t.subtype (fun v => v ∈ p)) hcard
      ((homogeneous_subtype_iff G p t hmem).mpr hht)
  · intro h s hs hhs t ht hht
    let u := t.image (Subtype.val : ↥((s : Set (Fin 20))ᶜ) → Fin 20)
    have hu : u.card = 4 := by
      simpa only [u, Finset.card_image_of_injective _ Subtype.val_injective] using ht
    have hdisj : Disjoint s u := by
      apply Finset.disjoint_left.mpr
      intro v hv hvu
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hvu
      exact w.property (hw ▸ hv)
    have hhu : Homogeneous G (u : Set (Fin 20)) :=
      homogeneous_image_comap G Subtype.val t hht
    exact h s u hs hu hdisj ⟨hhs, hhu⟩

end A403114
