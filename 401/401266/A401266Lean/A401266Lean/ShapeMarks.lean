import A401266Lean.ShapeDistinct

/-! Only cross pairs and links from the last vertex carry labels. In the star the designated vertex may occupy any of the three slots. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LastShapes
open SevenRoutes
variable {D E S B W X Y : Points} {G M : Family} {w a b c d : ℕ} {e : ℕ → ℕ}
variable {L : Points} {lab : Points → ℕ}

theorem Pattern.no_extra_pair (m : Pattern Y G D E w L) (sub : T ⊆ E) :
    T ∉ cross D E ∪ links w L := by
  intro ht
  rcases mem_union.mp ht with u|u
  · obtain ⟨i,di,hi⟩ := mem_biUnion.mp u
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact disjoint_left.mp m.2.2.1 di (sub (mem_insert_self _ _))
  · obtain ⟨i,_,rfl⟩ := mem_image.mp u
    exact m.2.2.2.1 (mem_union_right _ (sub (mem_insert_self _ _)))

theorem Pattern.last (m : Pattern Y G D E w L) (nx : x ≠ w) :
    ({w,x} : Points) ∈ cross D E ∪ links w L ↔ x ∈ L := by
  constructor
  · intro ht
    rcases mem_union.mp ht with u|u
    · obtain ⟨i,di,hi⟩ := mem_biUnion.mp u
      obtain ⟨j,ej,eq⟩ := mem_image.mp hi
      have sub : ({i,j} : Points) ⊆ D ∪ E :=
        insert_subset (mem_union_left _ di) (singleton_subset_iff.mpr (mem_union_right _ ej))
      rw [eq] at sub
      exact (m.2.2.2.1 (sub (mem_insert_self _ _))).elim
    · obtain ⟨i,li,eq⟩ := mem_image.mp u
      have mem : x ∈ ({w,i} : Points) := by rw [eq]; simp
      rwa [mem_singleton.mp ((mem_insert.mp mem).resolve_left nx)]
  · exact fun hx => mem_union_right _ (mem_image.mpr ⟨x,hx,rfl⟩)

theorem Pattern.slot (m : Pattern Y G D E w L) (sz : E.card = 2) {i j k : ℕ}
    (ord : D = {i,j,k}) :
    L = {i} ∨ L = {j} ∨ L = {k} := by
  rcases m.2.2.2.2.1 with ⟨_,p,hp,rfl⟩|⟨sz',_⟩
  · simp only [ord,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> simp
  · omega

theorem Pattern.last_three (m : Pattern Y G D E w L) (sz : E.card = 3)
    (h : System V H) (ok : Labels H X (kept D E w) (cross D E ∪ links w L) lab)
    (sep : Disjoint (kept D E w) X) :
    (∀ i ∈ D, ({w,i} : Points) ∉ cross D E ∪ links w L) ∧
    (E.image (fun i => lab {w,i})).card = 3 := by
  have le : L = E := m.2.2.2.2.1.elim (fun t => by have := t.1; omega) And.right
  have nw := m.2.2.2.1
  constructor
  · intro i hi u
    have ne : i ≠ w := fun z => nw (mem_union_left _ (z ▸ hi))
    exact disjoint_left.mp m.2.2.1 hi (le ▸ (m.last ne).mp u)
  · rw [ok.count h sep _ (fun z => nw (mem_union_right _ z)),sz]
    intro i hi
    exact mem_union_right _ (mem_image.mpr ⟨i,le.symm ▸ hi,rfl⟩)

end LastShapes

end A401266Lean
