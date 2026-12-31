import A404254Lean.Term25.Maximal

/-! Transport all five masks by the same relabeling of the 13 columns. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G H : Graph} {D X Y W : Vertices} {f : ℕ → ℕ}

theorem move_inter (e : Relabel G H D f) (a : X ⊆ D) (b : Y ⊆ D) :
    (X ∩ Y).image f = X.image f ∩ Y.image f := by
  ext i
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hj).1,
      mem_image_of_mem _ (mem_inter.mp hj).2⟩
  · intro h
    obtain ⟨u,v⟩ := mem_inter.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp u
    obtain ⟨k,hk,l⟩ := mem_image.mp v
    have := e.inj (b hk) (a hj) l
    subst k
    exact mem_image_of_mem _ (mem_inter.mpr ⟨hj,hk⟩)

theorem move_subtract (e : Relabel G H D f) (a : X ⊆ D) :
    (D \ X).image f = D.image f \ X.image f := by
  ext i
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨m,o⟩ := mem_sdiff.mp hj
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ m,?_⟩
    intro k
    obtain ⟨l,hl,p⟩ := mem_image.mp k
    exact o (e.inj (a hl) m p ▸ hl)
  · intro h
    obtain ⟨k,o⟩ := mem_sdiff.mp h
    obtain ⟨l,hl,rfl⟩ := mem_image.mp k
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hl,fun g => o (mem_image_of_mem _ g)⟩)

theorem MaxRow.move (h : MaxRow G D X) (e : Relabel G H D f) :
    MaxRow H (D.image f) (X.image f) := by
  refine ⟨image_mono _ h.sub,(e.sub h.sub).forbidden.mpr h.free,?_⟩
  intro i hi out g
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  apply h.stop j hj (fun m => out (mem_image_of_mem f m))
  apply (e.sub (insert_subset hj h.sub)).forbidden.mp
  rwa [image_insert]

theorem MaxRow.move_pair (h : MaxRow G (D \ Y) X) (e : Relabel G H D f) (a : Y ⊆ D) :
    MaxRow H (D.image f \ Y.image f) (X.image f) := by
  rw [← move_subtract e a]
  exact h.move (e.sub sdiff_subset)

theorem Covers.move {r : ℕ → Vertices} (h : Covers G W D r)
    (e : Relabel G H D f) (a : ∀ i ∈ W, r i ⊆ D) :
    Covers H W (D.image f) (fun i => (r i).image f) := by
  intro p hp q hq lo hi k t
  obtain ⟨u,hu,rfl⟩ := Relabel.lift_subset hq
  rw [(e.sub hu).size] at lo hi k
  obtain ⟨i,mi,h'⟩ := h p hp u hu lo hi k (mt (e.sub hu).triangles.mpr t)
  refine ⟨i,mi,?_⟩
  rw [← move_inter e hu (a _ (hp mi))]
  have j := (e.sub (Subset.trans (inter_subset_left (s₁:=u) (s₂:=r i)) hu)).forbidden (k:=2)
  rw [free_two_iff,free_two_iff] at j
  exact not_iff_not.mp j |>.mpr h'

theorem pull_no_five (e : Relabel G H D f) (test : NoFiveRows H (D.image f)) :
    NoFiveRows G D := by
  intro W c x mx y my xy r u v w h
  have a := Subset.trans u.sub sdiff_subset
  have b := Subset.trans v.sub sdiff_subset
  refine test W c x mx y my xy (fun i => (r i).image f)
    (u.move_pair e b) (v.move_pair e a) (fun i m l k => (w i m l k).move e) (h.move e ?_)
  intro i mi
  by_cases p : i = x
  · exact p.symm ▸ a
  by_cases q : i = y
  · exact q.symm ▸ b
  exact (w i mi p q).sub

theorem two_from_rep (b : Bad G W) (n : W.card = 25)
    (rep : ∀ D ⊆ W, D.card = 13 → G.free D 5 → G.alphaLE D 2 →
      ∃ f, Relabel G H D f ∧ D.image f = X) (test : NoFiveRows H X) :
    SeesTwo G W := by
  refine b.two_of_no_rows n ?_
  intro D ds c f a
  obtain ⟨g,l,rfl⟩ := rep D ds c f a
  exact pull_no_five l test

theorem miss_update {x : ℕ} :
    ¬G.hasEdge (Y ∩ insert x X) ↔ ¬G.hasEdge (Y ∩ X) ∧
      (x ∈ Y → ¬(G.nbr (Y ∩ X) x).Nonempty) := by
  by_cases e : x ∈ Y
  · have h : Y ∩ insert x X = insert x (Y ∩ X) := by
      ext; simp only [mem_insert,mem_inter]; grind
    rw [h,edge_insert_iff,not_or,imp_iff_right e]
  · have h : Y ∩ insert x X = Y ∩ X := by
      ext; simp only [mem_insert,mem_inter]; grind
    simp [h,e]

end A404254Lean.Term25
