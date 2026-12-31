import A404254Lean.Term25.Represent
import A404254Lean.Term25.Transport
import A404254Lean.Term25.Upper

/-! Numbering an arbitrary set and carrying all cross masks by one map. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G H : Graph} {s A B : Vertices} {f : ℕ → ℕ}

theorem comp_move (r : Relabel G H s f) : Relabel G.compl H.compl s f := by
  refine ⟨r.inj,?_⟩
  intro i m j p
  change (f i ≠ f j ∧ ¬H.adj (f i) (f j)) ↔ (i ≠ j ∧ ¬G.adj i j)
  rw [r.edge i m j p]
  exact and_congr (not_congr ⟨r.inj m p,congrArg f⟩) Iff.rfl

theorem move_edge (r : Relabel G H s f) : H.hasEdge (s.image f) ↔ G.hasEdge s := by
  constructor
  · rintro ⟨i,m,j,p,e⟩
    obtain ⟨x,l,rfl⟩ := mem_image.mp m
    obtain ⟨y,u,rfl⟩ := mem_image.mp p
    exact ⟨x,l,y,u,(r.edge _ l _ u).mp e⟩
  rintro ⟨x,l,y,u,e⟩
  exact ⟨_,mem_image_of_mem _ l,_,mem_image_of_mem _ u,(r.edge _ l _ u).mpr e⟩

theorem mask_move (r : Relabel G H s f) (a : A ⊆ s) (b : B ⊆ s) :
    H.hasEdge (A.image f ∩ B.image f) ↔ G.hasEdge (A ∩ B) := by
  rw [← move_inter r a b]
  exact move_edge (r.sub (Subset.trans inter_subset_left a))

theorem move_rows (r : Relabel G H s f) (row : ℕ → Vertices) (h : ∀ i, row i ⊆ s) :
    ∃ q : ℕ → Vertices, ∀ i, q i ⊆ s.image f ∧ (q i).card = (row i).card ∧
    ∀ U ⊆ s, H.hasEdge (U.image f ∩ q i) ↔ G.hasEdge (U ∩ row i) :=
  ⟨fun i => (row i).image f,fun i => ⟨image_subset_image (h i),(r.sub (h i)).size,
    fun _ a => mask_move r a (h i)⟩⟩

def Numbered : Class := fun _ t => t = range t.card

theorem numbered (n : s.card = 25) (G : Graph) :
    ∃ H f, Relabel G H s f ∧ s.image f = range 25 := by
  have rules : Steps (fun _ _ => True) Numbered 25 := by
    constructor
    · intro J t _ c
      obtain ⟨v,rfl⟩ := card_eq_one.mp c
      refine ⟨J,fun _ => 0,⟨?_,?_⟩,?_⟩
      · intro i p j q _
        exact (mem_singleton.mp p).trans (mem_singleton.mp q).symm
      · intro i p j q
        rw [mem_singleton.mp p,mem_singleton.mp q]
        simp [J.loop]
      · simp [Numbered]
    intro J t h _
    have o : t.card ∉ t := by
      intro p
      have j : t.card ∈ range t.card := by exact mem_of_subset (show t = range t.card from h).le p
      exact (Nat.lt_irrefl _) (mem_range.mp j)
    refine ⟨t.card,o,?_⟩
    intro X _ _ _
    refine ⟨_,id,⟨fun _ _ _ _ e => e,fun _ _ _ _ => Iff.rfl⟩,?_⟩
    unfold Numbered
    rw [image_id,card_insert_of_notMem o,range_add_one]
    exact congrArg (insert t.card) h
  obtain ⟨H,f,r,q⟩ := induction_cover (G:=G) (s:=s) rules (fun _ _ => trivial)
    (fun _ _ => trivial) trivial (by omega) n.le
  unfold Numbered at q
  rw [r.size,n] at q
  exact ⟨H,f,r,q⟩

theorem witness_outside {i j : ℕ} (o : 25 ≤ i ∨ 25 ≤ j) : ¬witness.adj i j :=
  fun h => o.elim (not_le.mpr h.1) (not_le.mpr h.2.1)

theorem range_lower : 8 ≤ F 25 ↔ ∀ G, ¬Bad G (range 25) := by
  rw [lower_iff]
  refine ⟨fun h G => h _ _ (card_range _),?_⟩
  intro h G s n b
  obtain ⟨H,f,r,e⟩ := numbered n G
  apply h H
  rw [← e]
  exact ⟨r.forbidden.mpr b.free,r.all_hit.mpr b.hits⟩

end A404254Lean.Term25
