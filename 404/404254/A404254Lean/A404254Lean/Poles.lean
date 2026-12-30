import A404254Lean.Wheel

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s u : Vertices} {x : ℕ}

theorem clique_rest (c : G.clique u) (hx : x ∈ u) (sub : u ⊆ s) :
    u.erase x ⊆ G.nbr s x := by
  intro y hy
  obtain ⟨yx,yu⟩ := mem_erase.mp hy
  exact mem_filter.mpr ⟨sub yu,c hx yu yx.symm⟩

theorem from_links {k : ℕ} (f : ∀ v ∈ s, G.free (G.nbr s v) k) : G.free s (k+1) := by
  intro u hu c
  by_contra! e
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < u.card by omega)
  have d := f x (hu hx) _ (clique_rest c hx hu) (clique_sub (erase_subset ..) c)
  have := card_erase_add_one hx
  omega

end A404254Lean.Graph

namespace A404254Lean.Seventeen
open Finset Graph
open scoped Classical

theorem ico_free : I.free base 4 :=
  from_links (fun _ hv => free_three_iff.mpr (ring_free hv))

theorem poles_separate {x : ℕ} (hx : x ∈ base) (a : H.adj 10 x) (b : H.adj 11 x) :
    False := by
  have p : 10 ∈ base := by decide
  have q : 11 ∈ base := by decide
  have ax := ne a
  have bx := ne b
  have u : I.adj 10 x := by
    rcases (core_edges p hx).mp a with e|e|e
    · exact e
    · exact absurd e.2.symm bx
    · omega
  have w : I.adj 11 x := by
    rcases (core_edges q hx).mp b with e|e|e
    · exact e
    · omega
    · exact absurd e.2.symm ax
  exact anti_no_common p hx u w

theorem old_edge {x y z : ℕ} (hx : x ∈ base) (hy : y ∈ base) (hz : z ∈ base)
    (e : H.adj x y) (p : H.adj x z) (q : H.adj y z) : I.adj x y := by
  rcases (core_edges hx hy).mp e with r|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact r
  · exact False.elim (poles_separate hz p q)
  · exact False.elim (poles_separate hz q p)

theorem inner_triangles {s : Vertices} (sub : s ⊆ base) : H.tri s ↔ I.tri s := by
  constructor
  · rintro ⟨x,hx,y,hy,z,hz,a,b,c⟩
    exact ⟨x,hx,y,hy,z,hz,old_edge (sub hx) (sub hy) (sub hz) a b c,
      old_edge (sub hx) (sub hz) (sub hy) b a (H.symm c),
      old_edge (sub hy) (sub hz) (sub hx) c (H.symm a) (H.symm b)⟩
  · exact fun e => Classical.byContradiction fun q => reduced q e

theorem poles_free : H.free base 4 := by
  intro u hu c
  by_contra! e
  refine (ico_free u hu ?_).not_ge e
  intro x hx y hy xy
  have pair : ({x,y} : Vertices) ⊆ u := by simp [insert_subset_iff,hx,hy]
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (u \ {x,y}).card by
    rw [card_sdiff_of_subset pair,show ({x,y} : Vertices).card = 2 by simp [xy]]; omega)
  obtain ⟨zu,out⟩ := mem_sdiff.mp hz
  simp only [mem_insert,mem_singleton,not_or] at out
  exact old_edge (hu hx) (hu hy) (hu zu) (c hx hy xy) (c hx zu (Ne.symm out.1)) (c hy zu (Ne.symm out.2))

theorem base_ind : H.alphaLE base 3 :=
  fun _ sub i => ico_ind _ sub (fun _ hx _ hy e => i hx hy (inner_edge e))

end A404254Lean.Seventeen
