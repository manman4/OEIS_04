import A401266Lean.LayerCompleteness
import A401266Lean.Relabel

/-! The two vertex classes of the incidence graph are the points and the blocks.
The only adjacency relation is membership, so a color-preserving isomorphism
is a pair of bijections preserving membership in both directions. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {W : Points} {J : Family}

def IncidenceIso (V : Points) (H : Family) (W : Points) (J : Family) : Prop :=
  ∃ (g : ℕ → ℕ) (f : Points → Points), V.image g = W ∧ H.image f = J ∧
    Set.InjOn g V ∧ Set.InjOn f H ∧ ∀ x ∈ V, ∀ p ∈ H, (x ∈ p ↔ g x ∈ f p)

def Iso (V : Points) (H : Family) (W : Points) (J : Family) : Prop :=
  ∃ g : Equiv.Perm ℕ, V.image g = W ∧ rename g H = J

theorem extend_map {g : ℕ → ℕ} (hi : Set.InjOn g V) :
    ∃ e : Equiv.Perm ℕ, ∀ x ∈ V, e x = g x := by
  induction V using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨e,he⟩ := ih (fun _ ha _ hb => hi (mem_insert_of_mem ha) (mem_insert_of_mem hb))
    refine ⟨e.trans (Equiv.swap (e x) (g x)),?_⟩
    intro y hy
    rw [Equiv.trans_apply]
    rcases mem_insert.mp hy with rfl | hy
    · exact Equiv.swap_apply_left _ _
    have hn : y ≠ x := fun eq => hx (eq ▸ hy)
    have hn' : e y ≠ g x := by
      rw [he _ hy]
      exact fun eq => hn (hi (mem_insert_of_mem hy) (mem_insert_self _ _) eq)
    rw [Equiv.swap_apply_of_ne_of_ne (fun eq => hn (e.injective eq)) hn',he _ hy]

theorem incidence_iff (h : System V H) (j : System W J) :
    IncidenceIso V H W J ↔ Iso V H W J := by
  constructor
  · rintro ⟨g,f,hg,hf,hi,_,adj⟩
    obtain ⟨e,he⟩ := extend_map hi
    refine ⟨e,(image_congr he).trans hg,?_⟩
    unfold rename
    refine Eq.trans (image_congr ?_) hf
    intro p hp
    have sub : p.image e ⊆ f p := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have hv := h.inside _ hp hx
      rw [he x hv]
      exact (adj x hv p hp).mp hx
    have hm : f p ∈ J := by rw [← hf]; exact mem_image_of_mem _ hp
    exact eq_of_subset_of_card_le sub (by
      rw [card_image_of_injective _ e.injective,h.triple _ hp,j.triple _ hm])
  · rintro ⟨e,hg,hf⟩
    refine ⟨e,image e,hg,hf,e.injective.injOn,(image_injective e.injective).injOn,?_⟩
    intro x _ p _
    simp [e.injective.eq_iff]

theorem rename_restore (e : Equiv.Perm ℕ) (H M : Family) (x : ℕ) :
    rename e (restore H M x) = restore (rename e H) (rename e M) (e x) := by
  simp only [rename,restore,image_union,image_image,Function.comp_def,image_insert]

theorem Iso.move_marks {A : Type} (hi : Iso V H W J) (labels : A → ℕ) :
    ∃ (e : Equiv.Perm ℕ) (marks : A → ℕ), V.image e = W ∧ rename e H = J ∧
      (∀ a, marks a = e (labels a)) ∧ (∀ a, labels a ∈ V ↔ marks a ∈ W) ∧
      (∀ a b, labels a = labels b ↔ marks a = marks b) := by
  obtain ⟨e,rfl,rfl⟩ := hi
  exact ⟨e,e ∘ labels,rfl,rfl,fun _ => rfl,fun a => by simp [e.injective.eq_iff],
    fun _ _ => e.injective.eq_iff.symm⟩

end A401266Lean
