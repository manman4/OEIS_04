import A401266Lean.RouteGraph

/-! The four paths and cycles can be visited by first taking two distinct neighbours of a centre in increasing index order. A closing step either joins those neighbours or uses another common neighbour. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

variable {a b c d : ℕ} {A B C D W X Y : Points}
namespace SevenRoutes
variable {R : Points} {E : Family} {k : ℕ}

def Ready (R : Points) (E : Family) (k : ℕ) (i j l : ℕ) : Prop :=
  i ∈ R ∧ j ∈ R ∧ l ∈ R ∧ j ≠ l ∧
    ({i,j} : Points) ∈ E ∧ ({i,l} : Points) ∈ E ∧
    (k = 4 ∨ (k = 5 ∧ (({j,l} : Points) ∈ E ∨
      ∃ u ∈ R, u ≠ i ∧ u ≠ j ∧ u ≠ l ∧ ({j,u} : Points) ∈ E ∧ ({l,u} : Points) ∈ E)))

theorem ready_cases :
    Ready {4,3,5} {{4,3},{3,5}} 4 3 4 5 ∧
    Ready {3,4,5} {{3,4},{4,5},{5,3}} 5 3 4 5 ∧
    Ready {3,5,4,6} {{3,5},{5,4},{4,6},{6,3}} 5 3 5 6 ∧
    Ready {3,5,6,4} {{3,5},{5,6},{6,4},{4,3}} 5 3 5 4 := by
  refine ⟨?_,?_,?_,?_⟩ <;> unfold Ready <;> decide +kernel

theorem Ready.detect {i j l : ℕ} (w : Ready R E k i j l) {e : ℕ → ℕ} (inj : Function.Injective e)
    (rank : ℕ → ℕ) (ordered : Set.InjOn rank (R.image e)) :
    Pattern (R.image e) (rename e E) k rank := by
  obtain ⟨hi,hj,hl,ne,ij,il,last⟩ := w
  have edge {u v : ℕ} (m : ({u,v} : Points) ∈ E) : ({e u,e v} : Points) ∈ rename e E := by
    simpa using (show ({u,v} : Points).image e ∈ rename e E from mem_image_of_mem _ m)
  refine pattern_order (mem_image_of_mem _ hi) (mem_image_of_mem _ hj) (mem_image_of_mem _ hl)
    (edge ij) (edge il) ?_ rank (fun eq => ne (inj (ordered
      (mem_image_of_mem _ hj) (mem_image_of_mem _ hl) eq)))
  rcases last with m|⟨m,adj|⟨u,hu,a,b,c,d,e'⟩⟩
  · exact .inl m
  · exact .inr ⟨m,.inl (edge adj)⟩
  · exact .inr ⟨m,.inr ⟨_,mem_image_of_mem _ hu,inj.ne a,inj.ne b,inj.ne c,edge d,edge e'⟩⟩

theorem Route.permits (g : Route Y (restrict H Y) D R E k) (s : Sides V H a b c d X Y)
    (h : System V H) (selected : Points)
    (hx : x ∈ R) (fresh : x ∉ selected) :
    let M := row H (coreSet a b X D)
    Disjoint (M x) (selected.biUnion M) := by
  refine disjoint_left.mpr ?_
  intro p hp m
  obtain ⟨y,hy,py⟩ := mem_biUnion.mp m
  have ne : x ≠ y := fun eq => fresh (eq.symm ▸ hy)
  exact disjoint_left.mp (g.separate s h hx ne) hp py

end SevenRoutes

end A401266Lean
