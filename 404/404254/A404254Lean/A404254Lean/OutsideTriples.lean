import A404254Lean.SameFaces

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

open A404254Lean.Seventeen
variable {f : ℕ → ℕ}

noncomputable def diamond (G : Graph) (s : Vertices) (x y : ℕ) : Vertices :=
  insert x (insert y (G.nbr s x ∩ G.nbr s y))

theorem Reduced.diamondShape (g : G.Reduced s) (m : x ∈ s) (n : y ∈ s) (e : G.adj x y) :
    (G.diamond s x y).card = 4 ∧
    G.indep (G.nbr s x ∩ G.nbr s y) ∧ (G.nbr s x ∩ G.nbr s y).card = 2 := by
  have q' := g.twoFaces m n e
  refine ⟨?_,common_indep g.free m n e,q'⟩
  have a' : x ∉ G.nbr s x ∩ G.nbr s y := fun h => G.loop x (mem_filter.mp (mem_inter.mp h).1).2
  have b' : y ∉ G.nbr s x ∩ G.nbr s y := fun h => G.loop y (mem_filter.mp (mem_inter.mp h).2).2
  simp [diamond,ne e,a',b',q']

def spareA : Vertices := {2,8,6}
def spareB : Vertices := {3,9,7}
def capFour : Vertices := {10,0,1,4}

def ClearOf (A U : Vertices) : Prop :=
  A ⊆ base ∧ A.card = 3 ∧ Disjoint A U ∧
  ∀ i ∈ A, ∀ j ∈ A, ico i j = false ∧ j ≠ opposite i

theorem spareTable : sharedRing 10 0 = {1,4} ∧ ClearOf spareA capFour ∧
    ClearOf spareB capFour ∧ Disjoint spareA spareB := by
  unfold ClearOf
  decide +kernel

theorem imageSeparate {A B : Vertices} (h : Set.InjOn f ↑base)
    (a' : A ⊆ base) (b' : B ⊆ base) (e : Disjoint A B) :
    Disjoint (A.image f) (B.image f) := by
  apply disjoint_left.mpr
  intro t m n
  obtain ⟨i,u',rfl⟩ := mem_image.mp m
  obtain ⟨j,v',q'⟩ := mem_image.mp n
  have eq := h (b' v') (a' u') q'
  exact disjoint_left.mp e u' (eq ▸ v')

namespace Chart
variable (r : G.Chart s f)
include r

theorem mappedCap : G.diamond s (f 10) (f 0) = capFour.image f := by
  have b' : I.nbr base 10 ∩ I.nbr base 0 = sharedRing 10 0 := by
    ext t
    simp [I,nbr,sharedRing,ring5,and_assoc]
    exact fun a' _ _ => a'
  rw [diamond,← r.sharedImage (mem_range.mpr (by decide)) (mem_range.mpr (by decide)),
    b',spareTable.1,capFour]
  simp only [image_insert]

theorem safeImage {H : Graph} (a' : H.ExtraAllowed f) (h : ClearOf L capFour) :
    L.image f ⊆ s ∧ (L.image f).card = 3 ∧ H.indep (L.image f) ∧
    Disjoint (L.image f) (G.diamond s (f 10) (f 0)) := by
  obtain ⟨m,n,d,q'⟩ := h
  refine ⟨image_subset_iff.mpr (fun _ t' => r.onBase (m t')),
    (r.toRelabel.sub m).size.trans n,?_,?_⟩
  · intro v hv w hw e
    obtain ⟨i,li,rfl⟩ := mem_image.mp hv
    obtain ⟨j,lj,rfl⟩ := mem_image.mp hw
    obtain ⟨z',u'⟩ := q' _ li _ lj
    exact Bool.false_ne_true (z'.symm.trans ((a' _ (m li) _ (m lj) e).resolve_right u'))
  rw [r.mappedCap]
  exact imageSeparate r.inj m (by decide : capFour ⊆ base) d

end Chart
end A404254Lean.Graph
