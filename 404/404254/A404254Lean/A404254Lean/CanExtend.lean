import A404254Lean.ExtendPool

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

def canExtend (G : Graph) : ℕ → Vertices → Vertices → Prop
  | 0,_,_ => True
  | 1,_,s => s.Nonempty
  | k+2,u,s => ∃ i ∈ s, k+2 ≤ (s.filter (fun j => i ≤ j)).card ∧
      G.canExtend (k+1) (insert i u) (G.nextPool u s i)

theorem possible_succ (a : G.poolValid u s) :
    G.possible u s (k+1) ↔ ∃ i ∈ s, k+1 ≤ (s.filter (fun j => i ≤ j)).card ∧
      G.possible (insert i u) (G.nextPool u s i) k := by
  constructor
  · rintro ⟨w,b,c,d⟩
    obtain ⟨i,m,l⟩ := exists_min_image w id (card_pos.mp (by omega))
    have sub : w ⊆ s.filter (fun j => i ≤ j) :=
      fun j hj => mem_filter.mpr ⟨b hj,l j hj⟩
    refine ⟨i,b m,c ▸ card_le_card sub,w.erase i,?_,by rw [card_erase_of_mem m,c,Nat.add_sub_cancel],?_⟩
    · intro j hj
      obtain ⟨e,f⟩ := mem_erase.mp hj
      refine mem_filter.mpr ⟨b f,lt_of_le_of_ne (l j f) e.symm,?_⟩
      intro t
      have tri := (conflict_test (a.2 _ (b m)).2 (a.2 _ (b f)).2).mpr t
      exact d (tri_mono (insert_subset (mem_union_left _ f)
        (insert_subset (mem_union_left _ m) subset_union_right)) tri)
    · rw [union_insert,← insert_union,insert_erase m]
      exact d
  · rintro ⟨i,m,_,w,b,c,d⟩
    have ni : i ∉ w := fun h => lt_irrefl i (mem_filter.mp (b h)).2.1
    have sub : w ⊆ s := fun _ h => (mem_filter.mp (b h)).1
    refine ⟨insert i w,insert_subset m sub,by rw [card_insert_of_notMem ni,c],?_⟩
    rwa [insert_union,← union_insert]

theorem canExtend_iff (a : G.poolValid u s) (k : ℕ) :
    G.canExtend k u s ↔ G.possible u s k := by
  induction k generalizing u s with
  | zero =>
    exact ⟨fun _ => ⟨∅,empty_subset _,card_empty,by simpa using a.1⟩,fun _ => trivial⟩
  | succ k ih =>
    cases k with
    | zero => exact (possible_one a).symm
    | succ k =>
      rw [canExtend,possible_succ a]
      exact ⟨fun ⟨i,m,l,b⟩ => ⟨i,m,l,(ih (nextPool_valid a m)).mp b⟩,
        fun ⟨i,m,l,b⟩ => ⟨i,m,l,(ih (nextPool_valid a m)).mpr b⟩⟩

end A404254Lean.Graph
