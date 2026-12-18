import A403799Lean.Links
import A403799Lean.Relabel

/-! Root deletion commutes with isomorphisms that take the chosen root
to zero. Old labels 0..13 correspond to labels 1..14 of the STS. -/
namespace A403799
open Finset

def adjoinRoot (T M : Blocks 14) : Blocks 15 :=
  T.image (fun s => s.image Fin.succ) ∪ M.image (fun s => insert 0 (s.image Fin.succ))

def dropRoot (U : Blocks 15) : Blocks 14 :=
  (univ.powersetCard 3).filter fun s => s.image Fin.succ ∈ U

lemma restrict_perm (q : Equiv.Perm (Fin 15)) (h : q 0 = 0) :
    ∃ g : Equiv.Perm V14, ∀ x : V14, q x.succ = (g x).succ := by
  have point (x : V14) : ∃ y : V14, y.succ = q x.succ :=
    Fin.exists_succ_eq_of_ne_zero (by
      intro he
      exact Fin.succ_ne_zero x (q.injective (he.trans h.symm)))
  choose f hf using point
  have inj : Function.Injective f := by
    intro x y e
    apply Fin.succ_injective
    apply q.injective
    rw [← hf,← hf,e]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),fun x => (hf x).symm⟩

theorem root_transfer {T M : Blocks 14} (size : ∀ s ∈ T, s.card = 3)
    (q : Equiv.Perm (Fin 15)) (h : q 0 = 0) :
    ∃ g : Equiv.Perm V14, dropRoot (relabel q (adjoinRoot T M)) = relabel g T := by
  obtain ⟨g,comm⟩ := restrict_perm q h
  have through (s : Finset V14) :
      transport q (s.image Fin.succ) = (transport g s).image Fin.succ := by
    simp only [transport,image_image,Function.comp_def,comm]
  refine ⟨g,?_⟩
  ext s
  constructor
  · intro hs
    obtain ⟨t,ht,eq⟩ := mem_image.mp (mem_filter.mp hs).2
    rcases mem_union.mp ht with old|root
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp old
      rw [through] at eq
      exact mem_image.mpr ⟨u,hu,Finset.image_injective (Fin.succ_injective _) eq⟩
    · obtain ⟨u,_,rfl⟩ := mem_image.mp root
      have hit : (0 : Fin 15) ∈ s.image Fin.succ := by
        rw [← eq,transport,image_insert,h]
        simp
      simpa using hit
  · intro hs
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
      rw [transport,card_image_of_injective _ g.injective,size u hu]⟩,
      mem_image.mpr ⟨_,mem_union_left _ (mem_image_of_mem _ hu),through u⟩⟩
end A403799
