import A404254Lean.SubsetTests

/-! Necessary and sufficient tests for accepting a one-vertex extension. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {s X : Vertices} {G : Graph} {v k : ℕ}

theorem no_independent_four : G.alphaLE s 3 ↔ G.compl.free s 4 := by
  rw [alpha_iff, free_iff]
  simp only [clique_compl_iff]

theorem attach_criteria (a : G.admissible s) (hv : v ∉ s) (hx : X ⊆ s) :
    ((G.attach v X).free (insert v s) 4 ↔ ¬G.tri X) ∧
    ((G.attach v X).alphaLE (insert v s) 3 ↔ ¬G.compl.tri (s \ X)) := by
  have old := attach_old hv X G
  have b := adm_relabel old a
  rw [image_id] at b
  have tr := (old.sub hx).triangles
  rw [image_id] at tr
  have rr : Relabel G.compl (G.attach v X).compl (s \ X) id := by
    refine ⟨fun _ _ _ _ e => e, ?_⟩
    intro i hi j hj
    exact and_congr Iff.rfl (not_congr (old.edge i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1))
  have tc := rr.triangles
  rw [image_id] at tc
  constructor
  · rw [free_insert_iff,and_iff_right b.1,attach_nbr hv hx,free_three_iff,tr]
  · rw [no_independent_four,free_insert_iff,and_iff_right (no_independent_four.mp b.2.1),
        comp_nbr_eq hv,attach_nbr hv hx,free_three_iff,tc]

theorem hits_insert_iff (hv : v ∉ s) :
    G.hits (insert v s) (k+1) ↔ G.hits s (k+1) ∧
      ∀ u ⊆ s, u.card = k → ¬G.tri u → G.hasEdge (G.nbr u v) := by
  constructor
  · intro h
    refine ⟨hits_sub (subset_insert ..) h,?_⟩
    intro u hu c t
    have e : v ∉ u := fun i => hv (hu i)
    have q := h _ (insert_subset_insert v hu) (by rw [card_insert_of_notMem e,c])
    exact (tri_insert_iff.mp q).resolve_left t
  · rintro ⟨h,p⟩ t ht c
    by_cases m : v ∈ t
    · have u : t.erase v ⊆ s := by
        intro x hx
        obtain ⟨ne',mem⟩ := mem_erase.mp hx
        exact (mem_insert.mp (ht mem)).resolve_left ne'
      have b : (t.erase v).card = k := by rw [card_erase_of_mem m,c,Nat.add_sub_cancel]
      have a : G.tri (insert v (t.erase v)) := tri_insert_iff.mpr (or_iff_not_imp_left.mpr (p _ u b))
      rwa [insert_erase m] at a
    · exact h t (fun i hi => (mem_insert.mp (ht hi)).resolve_left (fun e => m (e ▸ hi))) c

theorem attach_seven (a : G.admissible s) (hv : v ∉ s) :
    (G.attach v X).hits (insert v s) 7 ↔
      ∀ u ⊆ s, u.card = 6 → ¬G.tri u → G.hasEdge (u ∩ X) := by
  have old := attach_old hv X G
  have b := adm_relabel old a
  rw [image_id] at b
  rw [hits_insert_iff hv,and_iff_right b.2.2]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro hu
  have tr := (old.sub hu).triangles
  have er := (old.sub (Subset.trans (show u ∩ X ⊆ u from inter_subset_left) hu)).forbidden (k:=2)
  rw [image_id] at tr
  rw [image_id,free_two_iff,free_two_iff] at er
  have eq : (G.attach v X).nbr u v = u ∩ X := by
    ext i
    by_cases hi : i ∈ u
    · simp [nbr,hi,attach,show i ≠ v from fun e => hv (e ▸ hu hi)]
    · simp [nbr,hi]
  rw [tr,eq,not_iff_not.mp er]

theorem attach_iff (a : G.admissible s) (hv : v ∉ s) (hx : X ⊆ s) :
    (G.attach v X).admissible (insert v s) ↔
      ¬G.tri X ∧ ¬G.compl.tri (s \ X) ∧
      ∀ u ⊆ s, u.card = 6 → ¬G.tri u → G.hasEdge (u ∩ X) := by
  rw [admissible,(attach_criteria a hv hx).1,(attach_criteria a hv hx).2,attach_seven (X:=X) a hv]

end A404254Lean.Graph
