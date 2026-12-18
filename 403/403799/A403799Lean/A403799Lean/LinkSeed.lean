import A403799Lean.Links
import A403799Lean.Equivariance

/-! The two link checks are ordinary finite matching problems. Old points
are numbered 0..13 here (1..14 in the completed triple system). -/
namespace A403799
open Finset

def fixedPairs : Blocks 14 :=
  {{0,1},{2,3},{4,5},{6,7},{8,9},{10,11},{12,13}}

def tailPts : Finset V14 := univ \ {0,1}

structure LinkChecks (templates : Fin 4 → Blocks 14) : Prop where
  first : ∀ M : Blocks 14, (∀ e ∈ M, e.card = 2) →
    (∀ v : V14, ∃! e, e ∈ M ∧ v ∈ e) → ∃ p, relabel p M = fixedPairs
  second : ∀ b : V14 → V14, MatchingOn tailPts b →
    (∀ x ∈ tailPts, ({x,b x} : Finset V14) ∉ fixedPairs) →
    ∃ (p : Equiv.Perm V14) (t : Fin 4), p 0 = 0 ∧ relabel p fixedPairs = fixedPairs ∧
      relabel p (tailPts.image fun x => ({x,b x} : Finset V14)) = templates t

lemma push_outside (p : Equiv.Perm V14) {f : Coloring 14 12} (hf : Valid f) :
    outside (push p f) = relabel p (outside f) := by
  symm
  apply eq_of_subset_of_card_le
  · intro d hd
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    obtain ⟨eu,unused⟩ := mem_sdiff.mp he
    have size := (mem_powersetCard.mp eu).2
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
      rw [transport,card_image_of_injective _ p.injective,size]⟩,?_⟩
    intro hit
    obtain ⟨q,hq,eq⟩ := mem_biUnion.mp hit
    have old : support q ∈ packed (allCherries (push p f)) := mem_image_of_mem _ hq
    rw [push_triangles p f (by decide) hf] at old
    obtain ⟨s,hs,rel⟩ := mem_image.mp old
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    have sub : transport p e ⊆ support q := (mem_powersetCard.mp eq).1
    rw [← rel] at sub
    exact unused (mem_biUnion.mpr ⟨t,ht,mem_powersetCard.mpr
      ⟨(image_subset_image_iff p.injective).mp sub,size⟩⟩)
  · rw [relabel,card_image_of_injective _ (Function.LeftInverse.injective
      (fun s => transport_undo p s)),(rooted_of_twelve hf).2.1,
      (rooted_of_twelve (push_valid p f hf)).2.1]

def seed14 (D : Blocks 14) := D.image (insert (0 : V14))

theorem second_seed {templates} (checks : LinkChecks templates)
    {P} (h : Rooted P fixedPairs) :
    ∃ (p : Equiv.Perm V14) (t : Fin 4), relabel p fixedPairs = fixedPairs ∧
      seed14 (templates t) ⊆ relabel p (packed P) := by
  obtain ⟨w,hw,_,b,_,_,hb,links,_⟩ := link_types h 0
  have one : w = 1 := by
    obtain ⟨e,he⟩ := card_eq_one.mp (h.2.2.2 0)
    have eq (z : V14) (hz : ({0,z} : Finset V14) ∈ fixedPairs) :
        ({0,z} : Finset V14) = e := by
      rw [← mem_singleton,← he]
      exact mem_filter.mpr ⟨hz,by simp⟩
    have hit : (1 : V14) ∈ ({0,w} : Finset V14) := by
      rw [eq w hw,← eq 1 (by decide)]
      simp
    simpa [eq_comm] using hit
  subst w
  have avoid (x) (hx : x ∈ tailPts) : ({x,b x} : Finset V14) ∉ fixedPairs := by
    intro used
    obtain ⟨s,hs,es⟩ := (links x hx).2.2
    rw [h.2.2.1] at used
    apply (mem_sdiff.mp used).2
    exact mem_biUnion.mpr ⟨s,hs,mem_powersetCard.mpr ⟨by rw [es]; simp,
      (mem_powersetCard.mp (mem_sdiff.mp used).1).2⟩⟩
  obtain ⟨p,t,p0,fix,rep⟩ := checks.second b hb avoid
  refine ⟨p,t,fix,?_⟩
  rw [← rep]
  intro s hs
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  obtain ⟨q,hq,eq⟩ := (links x hx).2.2
  exact mem_image.mpr ⟨support q,mem_image_of_mem _ hq,by rw [eq,transport,image_insert,p0]; rfl⟩

end A403799
