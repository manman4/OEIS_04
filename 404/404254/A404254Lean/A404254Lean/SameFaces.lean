import A404254Lean.ExtraEdges

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s L D : Vertices} {x i j k z w t u v : ℕ}
variable {a b : ℕ → ℕ} {p q : ℕ}
variable {y : ℕ}

open A404254Lean.Seventeen
variable {f : ℕ → ℕ}

variable {H : Graph}

def ExtraAllowed (H : Graph) (f : ℕ → ℕ) :=
  ∀ i ∈ base, ∀ j ∈ base, H.adj (f i) (f j) → I.adj i j ∨ j = opposite i

theorem noOppFace (a' : H.ExtraAllowed f) (m : i ∈ base) (n : j ∈ base) (l : k ∈ base)
    (e : H.adj (f i) (f j)) (u' : H.adj (f i) (f k)) (v' : H.adj (f j) (f k)) :
    I.adj i j := by
  rcases a' i m j n e with h|rfl
  · exact h
  have ik := (a' _ m _ l u').resolve_right (fun eq => ne v' (congrArg f eq.symm))
  have jk := (a' _ n _ l v').resolve_right fun eq =>
    ne u' (congrArg f (eq.trans (oppTwice m)).symm)
  exact False.elim (anti_no_common m l ik jk)

namespace Chart
variable (r : G.Chart s f)
include r

theorem allExtras (sub : ∀ {x y}, x ∈ s → y ∈ s → G.adj x y → H.adj x y)
    (free : H.free s 4) : H.ExtraAllowed f := by
  intro i m j n e
  exact or_iff_not_imp_left.mpr (r.extraOnly sub free m n e)

theorem sameFaces (sub : ∀ {x y}, x ∈ s → y ∈ s → G.adj x y → H.adj x y)
    (a' : H.ExtraAllowed f) (d : L ⊆ s) : H.tri L ↔ G.tri L := by
  constructor
  · rintro ⟨x,m,y,n,z,l,e,u',v'⟩
    obtain ⟨i,h,rfl⟩ := r.indexOf (d m)
    obtain ⟨j,t',rfl⟩ := r.indexOf (d n)
    obtain ⟨k,w',rfl⟩ := r.indexOf (d l)
    exact ⟨_,m,_,n,_,l,(r.chartEdge h t').mpr (noOppFace a' h t' w' e u' v'),
      (r.chartEdge h w').mpr (noOppFace a' h w' t' u' e (H.symm v')),
      (r.chartEdge t' w').mpr (noOppFace a' t' w' h v' (H.symm e) (H.symm u'))⟩
  rintro ⟨x,m,y,n,z,l,e,u',v'⟩
  exact ⟨_,m,_,n,_,l,sub (d m) (d n) e,sub (d m) (d l) u',sub (d n) (d l) v'⟩

end Chart
end A404254Lean.Graph
