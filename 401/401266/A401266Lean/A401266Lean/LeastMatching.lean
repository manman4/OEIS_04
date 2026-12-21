import A401266Lean.RowOptions

/-! The independent matching generator branches at the least remaining point, even after the cover is complete. The union of all possible hits bounds what a branch can achieve. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LeastMatching
open RowSearch

variable {D M E : Family}

def edges (E : Family) (V : Points) := E.filter (· ⊆ V)

inductive Visit (E : Family) : Points → Family → Family → Prop where
  | done : Visit E ∅ ∅ ∅
  | skip {V D M x} (hx : x ∈ V) (lo : ∀ y ∈ V, x ≤ y)
      (possible : Hits D (edges E V)) (child : Visit E (V.erase x) D M) :
      Visit E V D M
  | pair {V D M x y} (hx : x ∈ V) (lo : ∀ z ∈ V, x ≤ z)
      (possible : Hits D (edges E V)) (hy : y ∈ V.erase x) (ok : ({x,y} : Points) ∈ E)
      (child : Visit E ((V.erase x).erase y) (rest D {x,y}) M) :
      Visit E V D (insert {x,y} M)

theorem possible_hits (m : Feasible (edges E V) D M) : Hits D (edges E V) := by
  intro t ht
  obtain ⟨p,hp,sub⟩ := m.2.2 _ ht
  exact ⟨p,m.1 hp,sub⟩

theorem Visit.sound (v : Visit E V D M) : Feasible (edges E V) D M := by
  induction v with
  | done => exact ⟨empty_subset _,by simp,by simp [Hits]⟩
  | skip _ _ _ _ ih =>
    exact ⟨fun _ hp => mem_filter.mpr ⟨(mem_filter.mp (ih.1 hp)).1,
      (mem_filter.mp (ih.1 hp)).2.trans (erase_subset _ _)⟩,ih.2⟩
  | @pair V D M x y hx _ _ hy ok _ ih =>
    have sep {p : Points} (hp : p ∈ M) : Disjoint ({x,y} : Points) p := by
      apply disjoint_left.mpr
      intro z hz zp
      obtain ⟨ny,ma⟩ := mem_erase.mp ((mem_filter.mp (ih.1 hp)).2 zp)
      exact (show z ∉ ({x,y} : Points) by simp [(mem_erase.mp ma).1,ny]) hz
    refine ⟨insert_subset (mem_filter.mpr ⟨ok,insert_subset hx
      (singleton_subset_iff.mpr (mem_erase.mp hy).2)⟩) ?_,?_,?_⟩
    · intro p hp
      obtain ⟨m,s⟩ := mem_filter.mp (ih.1 hp)
      exact mem_filter.mpr ⟨m,(s.trans (erase_subset _ _)).trans (erase_subset _ _)⟩
    · intro p hp q hq ne
      rcases mem_insert.mp hp with rfl|pm
      · exact sep ((mem_insert.mp hq).resolve_left (Ne.symm ne))
      rcases mem_insert.mp hq with rfl|qm
      · exact (sep pm).symm
      exact ih.2.1 pm qm ne
    · intro t ht
      by_cases sub : ({x,y} : Points) ⊆ t
      · exact ⟨_,mem_insert_self _ _,sub⟩
      obtain ⟨q,m,s⟩ := ih.2.2 t (mem_filter.mpr ⟨ht,sub⟩)
      exact ⟨_,mem_insert_of_mem m,s⟩

theorem complete (size : ∀ p ∈ E, p.card = 2) (m : Feasible (edges E V) D M) :
    Visit E V D M := by
  induction V using Finset.strongInductionOn generalizing D M with
  | _ V ih =>
    have dim {p : Points} (hp : p ∈ M) : p.card = 2 := size _ (mem_filter.mp (m.1 hp)).1
    by_cases empty : V = ∅
    · have me : M = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
        have q := card_le_card (mem_filter.mp (m.1 hp)).2
        simp [dim hp,empty] at q
      have de : D = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
        obtain ⟨p,hp,_⟩ := m.2.2 t ht
        simp [me] at hp
      subst V M D
      exact .done
    have nv := nonempty_iff_ne_empty.mpr empty
    let x := V.min' nv
    have hx : x ∈ V := min'_mem V nv
    have lo : ∀ z ∈ V, x ≤ z := fun z hz => min'_le _ _ hz
    by_cases used : ∃ p ∈ M, x ∈ p
    · obtain ⟨p,hp,xp⟩ := used
      obtain ⟨y,eq⟩ := card_eq_one.mp (show (p.erase x).card = 1 by
        rw [card_erase_of_mem xp,dim hp])
      have hy : y ∈ p.erase x := by rw [eq]; simp
      have ep := insert_erase xp
      rw [eq] at ep
      subst p
      obtain ⟨ok,s⟩ := mem_filter.mp (m.1 hp)
      have yv := mem_erase.mpr ⟨(mem_erase.mp hy).1,s (mem_erase.mp hy).2⟩
      rw [← insert_erase hp]
      refine .pair hx lo (possible_hits m) yv ok (ih _ (erase_ssubset yv |>.trans (erase_ssubset hx))
        ⟨?_,fun _ hq _ hr => m.2.1 (mem_erase.mp hq).2 (mem_erase.mp hr).2,?_⟩)
      · intro q hq
        obtain ⟨ne,qm⟩ := mem_erase.mp hq
        obtain ⟨qe,sq⟩ := mem_filter.mp (m.1 qm)
        refine mem_filter.mpr ⟨qe,?_⟩
        intro z hz
        have nz : z ∉ ({x,y} : Points) := disjoint_left.mp (m.2.1 qm hp ne) hz
        simp only [mem_insert,mem_singleton,not_or] at nz
        exact mem_erase.mpr ⟨nz.2,mem_erase.mpr ⟨nz.1,sq hz⟩⟩
      · intro t ht
        obtain ⟨td,no⟩ := mem_filter.mp ht
        obtain ⟨q,qm,sq⟩ := m.2.2 _ td
        exact ⟨q,mem_erase.mpr ⟨fun e => no (e ▸ sq),qm⟩,sq⟩
    · refine .skip hx lo (possible_hits m) (ih _ (erase_ssubset hx) ⟨?_,m.2⟩)
      intro q hq
      obtain ⟨qe,sq⟩ := mem_filter.mp (m.1 hq)
      exact mem_filter.mpr ⟨qe,fun z hz => mem_erase.mpr ⟨by
        rintro rfl; exact used ⟨q,hq,hz⟩,sq hz⟩⟩

theorem visit_iff : Visit (unused H V) V D M ↔ Feasible (unused H V) D M := by
  have eq : edges (unused H V) V = unused H V :=
    filter_true_of_mem fun _ hp => (mem_powersetCard.mp (mem_filter.mp hp).1).1
  exact ⟨fun v => eq ▸ v.sound,fun m => complete
    (fun _ hp => (mem_powersetCard.mp (mem_filter.mp hp).1).2) (by rw [eq]; exact m)⟩

end LeastMatching

end A401266Lean
