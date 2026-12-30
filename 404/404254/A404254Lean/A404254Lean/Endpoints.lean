import A404254Lean.Ramsey

/-! The first five values, and the reduction of an interval to its endpoints. -/
namespace A404254Lean
open Finset Graph
open scoped Classical

def complete : Graph where
  adj i j := i ≠ j
  symm := Ne.symm
  loop _ h := h rfl

def isolate (G : Graph) (z : ℕ) : Graph where
  adj i j := i ≠ z ∧ j ≠ z ∧ G.adj i j
  symm h := ⟨h.2.1,h.1,G.symm h.2.2⟩
  loop _ h := G.loop _ h.2.2

variable {G : Graph} {s : Vertices} {z : ℕ}
theorem tri_isolate :
    (isolate G z).tri s ↔ G.tri (s.erase z) := by
  constructor
  · rintro ⟨i,hi,j,hj,k,hk,x,y,w⟩
    exact ⟨i,mem_erase.mpr ⟨x.1,hi⟩,j,mem_erase.mpr ⟨x.2.1,hj⟩,
      k,mem_erase.mpr ⟨y.2.1,hk⟩,x.2.2,y.2.2,w.2.2⟩
  · rintro ⟨i,hi,j,hj,k,hk,x,y,w⟩
    obtain ⟨a,hi⟩ := mem_erase.mp hi
    obtain ⟨b,hj⟩ := mem_erase.mp hj
    obtain ⟨c,hk⟩ := mem_erase.mp hk
    exact ⟨i,hi,j,hj,k,hk,⟨a,b,x⟩,⟨a,c,y⟩,⟨b,c,w⟩⟩

theorem b_isolate (G : Graph) (hz : z ∉ s) :
    (isolate G z).b (insert z s) = G.b s + 1 := by
  apply le_antisymm
  · apply b_le_iff.mpr
    intro u hu h
    have hs : u.erase z ⊆ s := by
      intro i hi
      exact (mem_insert.mp (hu (mem_of_mem_erase hi))).resolve_left (mem_erase.mp hi).1
    have := card_le_b hs (mt tri_isolate.mpr h)
    by_cases e : z ∈ u
    · have := card_erase_add_one e
      omega
    · rw [erase_eq_of_notMem e] at this
      omega
  · obtain ⟨u,hu,a,e⟩ := G.b_attained s
    have zu : z ∉ u := fun h => hz (hu h)
    have h : ¬(isolate G z).tri (insert z u) := by
      rw [tri_isolate,erase_insert zu]; exact a
    have b := card_le_b (insert_subset_insert z hu) h
    rwa [card_insert_of_notMem zu,e] at b

theorem free_isolate (h : G.free s 5) : (isolate G z).free (insert z s) 5 := by
  intro t ht c
  by_cases e : z ∈ t
  · have le : t ⊆ {z} := by
      intro i hi
      exact mem_singleton.mpr (Classical.byContradiction fun n => (c hi e n).2.1 rfl)
    have := card_le_card le
    simp at this
    omega
  · exact h _ (fun _ hi => (mem_insert.mp (ht hi)).resolve_left
      (fun eq => e (eq ▸ hi))) (fun _ hi _ hj n => (c hi hj n).2.2)

theorem complete_bound (s : Vertices) : complete.b s ≤ 2 := by
  apply b_le_iff.mpr
  intro u _ a
  exact le_of_not_gt fun e => a (clique_tri (fun _ _ _ _ h => h) e)

theorem complete_free {s : Vertices} (h : s.card < 5) : complete.free s 5 :=
  fun _ ht _ => lt_of_le_of_lt (card_le_card ht) h

theorem complete_four : complete.b (range 4) = 2 := by
  apply le_antisymm (complete_bound _)
  exact (lower_small (n:=2) le_rfl).trans ((F_mono (by decide : 2 ≤ 4)).trans
    (F_upper (card_range 4) (complete_free (by simp)) le_rfl))

theorem complete_four_extra : (isolate complete 4).b (range 5) = 3 := by
  rw [show range 5 = insert 4 (range 4) from range_add_one (n:=4), b_isolate complete (by simp),
    complete_four]

theorem first : F 1 = 1 := by
  obtain ⟨G,s,hs,_,e⟩ := F_attained 1
  exact le_antisymm (by have := G.b_le_card s; omega) (lower_small (by decide))

theorem two_to_four {n : ℕ} (l : 2 ≤ n) (r : n ≤ 4) : F n = 2 :=
  squeeze (lower_small le_rfl)
    (F_upper (card_range 4) (complete_free (by simp)) complete_four.le) l r

theorem fifth : F 5 = 3 := by
  apply le_antisymm _ lower_five
  apply F_upper (card_range 5) _ complete_four_extra.le
  rw [show range 5 = insert 4 (range 4) from range_add_one (n:=4)]
  exact free_isolate (complete_free (by simp))

end A404254Lean
