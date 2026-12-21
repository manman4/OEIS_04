import A401266Lean.CycleTests

/-! The two possible leaves agree with the adjacency predicates used by the
symmetry tests. No information about the other internal triples is required. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace Rows15

theorem matching_edges {L : Family} (m : PairsOn V L) (all : L.biUnion id = V) :
    ∃ f : ℕ → ℕ, ∀ x ∈ V, ∀ y ∈ V, (paired L x y ↔ matchEdges f x y) := by
  choose! f hf hp using fun x hx => m.partner all (x := x) hx
  refine ⟨f,fun x hx y hy => ⟨fun he => m.rule.uniq x hx _ (hf x hx) y hy (hp x hx) he,?_⟩⟩
  intro he
  unfold matchEdges at he
  exact he ▸ hp x hx

theorem triangle_edges (h : System V H) (shape : TriangleLeave V H) :
    ∃ (D : Points) (f : ℕ → ℕ) (a b : ℕ), D.card = 3 ∧ D.image f ⊆ V \ D ∧ Set.InjOn f D ∧
      (V \ D) \ D.image f = {a,b} ∧ a ≠ b ∧
      ∀ x ∈ V, ∀ y ∈ V, x ≠ y →
        (paired (unused H V) x y ↔ armEdges D f a b x y) := by
  obtain ⟨D,f,pr,sub,hi,arms,a,b,ne,tail,ea,eb⟩ := shape
  refine ⟨D,f,a,b,pr.2.1,sub,hi,tail,ne,?_⟩
  intro x hx y hy hn
  have eq : paired (unused H V) x y ↔ y ∈ missingPartners V H x :=
    (and_iff_right hn).trans (h.unused_iff hx).symm
  rw [eq]
  constructor
  · intro hm
    by_cases xd : x ∈ D
    · rw [(arms x xd).1,mem_insert,mem_erase] at hm
      exact hm.elim (fun e => Or.inr (Or.inl ⟨xd,e.symm⟩)) (fun he => Or.inl ⟨xd,he.2⟩)
    by_cases xm : x ∈ D.image f
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp xm
      rw [(arms u hu).2,mem_singleton] at hm
      subst y
      exact Or.inr (Or.inr (Or.inl ⟨hu,rfl⟩))
    have ht : x ∈ (V \ D) \ D.image f := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,xd⟩,xm⟩
    rw [tail,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · rw [ea,mem_singleton] at hm
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,hm⟩)))
    · rw [eb,mem_singleton] at hm
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,hm⟩)))
  · rintro (⟨xd,yd⟩|⟨xd,ex⟩|⟨yd,ey⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact (pr.2.2.2.1 _ xd).2 (mem_erase.mpr ⟨hn.symm,yd⟩)
    · rw [(arms _ xd).1,ex]; exact mem_insert_self _ _
    · rw [← ey,(arms _ yd).2]; exact mem_singleton_self _
    · rw [ea]; exact mem_singleton_self _
    · rw [eb]; exact mem_singleton_self _

end Rows15

end A401266Lean
