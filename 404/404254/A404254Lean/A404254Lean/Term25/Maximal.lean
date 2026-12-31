import A404254Lean.Term25.Five

/-! The endpoint masks must be maximal jointly, the others individually. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {D E X Y W s : Vertices} {x y : ℕ}

structure MaxRow (G : Graph) (D X : Vertices) : Prop where
  sub : X ⊆ D
  free : G.free X 4
  stop : ∀ i ∈ D, i ∉ X → ¬G.free (insert i X) 4

theorem MaxRow.largest (a : MaxRow G D X) (h : X ⊆ Y) (t : Y ⊆ D)
    (f : G.free Y 4) : Y = X := by
  apply Subset.antisymm _ h
  intro i hi
  by_contra e
  exact a.stop i (t hi) e (free_sub (insert_subset hi h) f)

theorem enlarge (a : X ⊆ D) (f : G.free X 4) :
    ∃ Y, X ⊆ Y ∧ MaxRow G D Y := by
  let p := D.powerset.filter (fun U => X ⊆ U ∧ G.free U 4)
  have spec (Z) : Z ∈ p ↔ Z ⊆ D ∧ X ⊆ Z ∧ G.free Z 4 := by
    simp only [p,mem_filter,mem_powerset]
  obtain ⟨Y,hy,m⟩ := exists_max_image p Finset.card
    ⟨X,(spec X).mpr ⟨a,Subset.refl _,f⟩⟩
  obtain ⟨t,h,k⟩ := (spec Y).mp hy
  refine ⟨Y,h,t,k,?_⟩
  intro i hi e g
  have l := m (insert i Y) ((spec _).mpr
    ⟨insert_subset hi t,Subset.trans h (subset_insert ..),g⟩)
  rw [card_insert_of_notMem e] at l
  omega

theorem enlarge_pair (a : X ⊆ D) (c : Y ⊆ D) (f : G.free X 4) (g : G.free Y 4)
    (dj : Disjoint X Y) :
    ∃ U V, X ⊆ U ∧ Y ⊆ V ∧ MaxRow G (D \ V) U ∧ MaxRow G (D \ U) V := by
  obtain ⟨U,xu,h⟩ := enlarge (subset_sdiff.mpr ⟨a,dj⟩) f
  obtain ⟨ud,uy⟩ := subset_sdiff.mp h.sub
  obtain ⟨V,yv,k⟩ := enlarge (subset_sdiff.mpr ⟨c,uy.symm⟩) g
  refine ⟨U,V,xu,yv,⟨subset_sdiff.mpr ⟨ud,(subset_sdiff.mp k.sub).2.symm⟩,
    h.free,?_⟩,k⟩
  exact fun i hi => h.stop i (sdiff_subset_sdiff (Subset.refl D) yv hi)

def Covers (G : Graph) (W D : Vertices) (r : ℕ → Vertices) :=
  ∀ p ⊆ W, ∀ q ⊆ D, 3 ≤ q.card → q.card ≤ 5 → p.card + q.card = 8 →
    ¬G.tri q → ∃ i ∈ p, G.hasEdge (q ∩ r i)

theorem Covers.prefix {r : ℕ → Vertices} (h : Covers G W D r) (a : X ⊆ W) :
    Covers G X D r := fun p u => h p (Subset.trans u a)

theorem Covers.mono {r t : ℕ → Vertices} (h : Covers G W D r)
    (a : ∀ i ∈ W, r i ⊆ t i) : Covers G W D t := by
  intro p hp q hq lo hi e g
  obtain ⟨i,m,j,b,k,c,z⟩ := h p hp q hq lo hi e g
  have sub := inter_subset_inter (Subset.refl q) (a i (hp m))
  exact ⟨i,m,j,sub b,k,sub c,z⟩

theorem Five.maximal (h : Five G W D x y) :
    ∃ r : ℕ → Vertices, MaxRow G (D \ r y) (r x) ∧ MaxRow G (D \ r x) (r y) ∧
      (∀ i ∈ W, i ≠ x → i ≠ y → MaxRow G D (r i)) ∧ Covers G W D r := by
  obtain ⟨U,V,xu,yv,a,c⟩ := enlarge_pair (G.nbr_subset D x) (G.nbr_subset D y)
    (h.rows x h.lone.left) (h.rows y h.lone.right) h.apart
  have ex (i : ℕ) : ∃ Z, i ∈ W → G.nbr D i ⊆ Z ∧ MaxRow G D Z := by
    by_cases e : i ∈ W
    · obtain ⟨Z,z⟩ := enlarge (G.nbr_subset D i) (h.rows i e)
      exact ⟨Z,fun _ => z⟩
    exact ⟨∅,fun k => (e k).elim⟩
  choose z hz using ex
  let r := fun i => if i = x then U else if i = y then V else z i
  have xy := ne h.lone.edge
  have rx : r x = U := by simp [r]
  have ry : r y = V := by simp [r,xy.symm]
  refine ⟨r,by rw [rx,ry]; exact a,by rw [rx,ry]; exact c,?_,?_⟩
  · intro i hi ix iy
    simpa [r,ix,iy] using (hz i hi).2
  · have cv : Covers G W D (G.nbr D) := by
      intro p hp q hq l u e tf
      obtain ⟨i,hi,j,hj,k,hk,jk⟩ := h.cover p hp q hq l u e tf
      have sub : G.nbr q i ⊆ q ∩ G.nbr D i :=
        subset_inter (G.nbr_subset q i) (filter_subset_filter _ hq)
      exact ⟨i,hi,j,sub hj,k,sub hk,jk⟩
    apply cv.mono
    intro i hi
    by_cases ix : i = x
    · rw [ix,rx]; exact xu
    by_cases iy : i = y
    · rw [iy,ry]; exact yv
    simpa [r,ix,iy] using (hz i hi).1

/-- The mathematical predicate to exclude on the 13-point input, before
transport to a canonical representative or sorting the five positions. -/
def NoFiveRows (G : Graph) (D : Vertices) :=
  ∀ W : Vertices, W.card = 5 → ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ r : ℕ → Vertices,
    MaxRow G (D \ r y) (r x) → MaxRow G (D \ r x) (r y) →
    (∀ i ∈ W, i ≠ x → i ≠ y → MaxRow G D (r i)) → ¬Covers G W D r

theorem Bad.two_of_no_rows (b : Bad G s) (n : s.card = 25)
    (test : ∀ D ⊆ s, D.card = 13 → G.free D 5 → G.alphaLE D 2 → NoFiveRows G D) :
    SeesTwo G s := by
  by_contra e
  obtain ⟨W,D,x,y,ds,h⟩ := b.five_of_failure n e
  obtain ⟨r,u,v,w,k⟩ := h.maximal
  exact test D ds h.size h.free h.alpha W h.five x h.lone.left y h.lone.right
    (ne h.lone.edge) r u v w k

end A404254Lean.Term25
