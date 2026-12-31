import A404254Lean.Term25.SideRows

/-! Catalogue coverage is conditional on the recorded search outputs.
The two center choices need not give equal intermediate counts. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G T : Graph} {H R : Vertices} {v x lo hi : ℕ}

def SidePass (G : Graph) (H : Vertices) (v lo hi : ℕ) (R : Vertices) (x : ℕ) :=
  let A := G.nbr H v
  let B := G.miss H v
  BudgetOK G A B R lo hi ∧ BudgetOK G A B (R.erase x) lo hi ∧
  Inside G (insert v (A ∪ insert x (B \ R))) ∧
  G.alphaLE (insert v (A ∪ insert x (B \ R))) 3 ∧
  (∀ z ∈ A, used (G.nbr A) (B \ R.erase x) z =
    used (G.nbr A) (B \ R) z + if G.adj x z then 1 else 0)

theorem side_step (h : Inside G H) (a : G.alphaLE H 3) (m : v ∈ H)
    (d : Between G H lo hi) (p : R ⊆ G.miss H v) (j : x ∈ R) :
    SidePass G H v lo hi R x := by
  have t : insert v (G.nbr H v ∪ insert x (G.miss H v \ R)) ⊆ H :=
    insert_subset m (union_subset (G.nbr_subset ..)
      (insert_subset ((mem_filter.mp (p j)).1) (Subset.trans sdiff_subset (G.miss_subset ..))))
  refine ⟨side_budget m d p,side_budget m d (Subset.trans (erase_subset ..) p),
    h.sub t,alpha_sub t a,?_⟩
  intro z l
  have e : G.miss H v \ R.erase x = insert x (G.miss H v \ R) := by
    ext i
    by_cases o : i = x
    · simp [o,p j]
    simp [o]
  rw [e,used_step (fun g => (mem_sdiff.mp g).2 j)]
  simp [nbr,(mem_filter.mp l).1,(mem_filter.mp l).2]

def SideDone (G : Graph) (H : Vertices) (v lo hi : ℕ) :=
  Between G H lo hi ∧ ∀ key, ∃ xs : List ℕ, xs.length = (G.miss H v).card ∧
    Walk key (SidePass G H v lo hi) 0 (G.miss H v) xs

theorem side_done (h : Inside G H) (a : G.alphaLE H 3) (m : v ∈ H)
    (d : Between G H lo hi) : SideDone G H v lo hi := by
  refine ⟨d,?_⟩
  intro key
  obtain ⟨xs,w⟩ := sorted_walk (key:=key) (k:=0)
    (fun _ p _ j _ => side_step h a m d p j) (Subset.refl _) (fun _ _ => Nat.zero_le _)
  exact ⟨xs,w.order.2.2.1,w⟩

def Entry (G : Graph) (H : Vertices) (t : Graph × Vertices) :=
  ∃ f, Relabel G t.1 H f ∧ H.image f = t.2

structure Catalogues where
  first : Fin 10 → Graph × Vertices
  second : Fin 137 → Graph × Vertices

structure CatalogChecks (c : Catalogues) : Prop where
  split : ∀ (G : Graph) (H : Vertices), H.card = 14 → Inside G H → G.alphaLE H 3 →
    ∀ v ∈ H, SideDone G H v 5 (G.nbr H v).card ∨ SideDone G H v (G.nbr H v).card 7 →
      ∃ i, Entry G H (c.first i)
  four : ∀ (G : Graph) (H : Vertices), H.card = 14 → Inside G H → SeesTwo G H →
    ∀ I, Four G H I → RFamily G (H \ I) → G.hits (H \ I) 8 →
      ∃ i, Entry G H (c.second i)
  maskA : ∀ i, NoMask (c.first i).1 (c.first i).2
  maskB : ∀ i, NoMask (c.second i).1 (c.second i).2

theorem ten_classes {c : Catalogues} (tests : CatalogChecks c) (n : H.card = 14)
    (h : Inside G H) (a : G.alphaLE H 3) :
    (∃ i, Entry G H (c.first i)) ∧ (∃ v ∈ H, SideDone G H v (G.nbr H v).card 7) := by
  obtain ⟨⟨v,m,d⟩,⟨x,j,t⟩⟩ := centers h a n
  exact ⟨tests.split G H n h a v m (.inl (side_done h a m d)),x,j,side_done h a j t⟩

theorem mask_pull {t : Graph × Vertices} (r : Entry G H t) (test : NoMask t.1 t.2) :
    NoMask G H := by
  obtain ⟨f,l,e⟩ := r
  rw [← e] at test
  intro U p k m hits
  apply test _ (image_subset_image p) (by rwa [(l.sub p).size]) (mt (l.sub p).triangles.mp m)
  intro A u
  obtain ⟨Q,q,rfl⟩ := Relabel.lift_subset u
  rw [(l.sub q).size,(l.sub q).triangles,mask_move l q p]
  exact hits _ q

theorem all_masks {c : Catalogues} (tests : CatalogChecks c) (n : H.card = 14)
    (h : Inside G H) (a : SeesTwo G H) : NoMask G H := by
  by_cases i : G.alphaLE H 3
  · obtain ⟨j,r⟩ := (ten_classes tests n h i).1
    exact mask_pull r (tests.maskA j)
  obtain ⟨I,u,k,f⟩ := not_not.mp (mt alpha_iff.mpr i)
  have l : Four G H I := ⟨u,k,f⟩
  obtain ⟨_,t,q⟩ := h.rest n l
  obtain ⟨j,r⟩ := tests.four G H n h a I l t q
  exact mask_pull r (tests.maskB j)

end A404254Lean.Term25
