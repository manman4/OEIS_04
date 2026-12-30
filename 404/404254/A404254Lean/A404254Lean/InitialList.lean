import A404254Lean.Preserve

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

noncomputable section

def initialList (G : Graph) (H : Vertices) (v : ℕ) :=
  byCost H (H.powerset.filter fun X =>
    G.ready (insert v H) v H.card X ∧ X.card + (17 - H.card - 5) ≤ H.card).toList

theorem initial_mem {X : Vertices} :
    X ∈ G.initialList H v ↔
    X ⊆ H ∧ G.ready (insert v H) v H.card X ∧ X.card + (17 - H.card - 5) ≤ H.card := by
  rw [initialList,(byCost_perm ..).mem_iff]
  simp

theorem initial_order (G : Graph) (H : Vertices) (v : ℕ) : ordered H (G.initialList H v) :=
  byCost_ordered ..

theorem initial_tests (hv : v ∉ H) (a : G.admissible H) (e : G.nbr H v = H)
    {X : Vertices} (b : X ⊆ H) :
    X ∈ G.initialList H v ↔
    (∀ i ∈ H, (G.nbr (insert v H) i).card = H.card → i ∉ X) ∧
    ¬G.compl.tri (H \ X) ∧ X.card + (17 - H.card - 5) ≤ H.card ∧
    (∀ u ⊆ H, u.card = 6 → ¬G.tri u → G.hasEdge (u ∩ X)) := by
  let s := insert v H
  let x := slot s
  let J := G.attach x X
  have n : x ∉ s := slot_free _
  have sub : H ⊆ s := subset_insert ..
  have out : x ∉ H := fun m => n (sub m)
  have off : x ∉ X := fun m => out (b m)
  have r : Relabel G J s id := attach_old n X G
  have q := r.sub sub
  have ad := adm_relabel q a
  rw [image_id] at ad
  have nbr : J.nbr H x = X := attach_nbr out b G
  have old : ∀ i ∈ H, (J.nbr s i).card = (G.nbr s i).card := by
    intro i hi
    simpa using r.degree (sub hi)
  have nv : v ∉ X := fun m => hv (b m)
  have xv : ¬J.adj x v := fun w => nv ((attach_row off G v).1.mp w)
  have eq : J.nbr H v = H := by
    ext i
    by_cases m : i ∈ H
    · have t : i ∈ G.nbr H v := e.symm ▸ m
      exact ⟨fun _ => m,fun _ => mem_filter.mpr
        ⟨m,(r.edge v (mem_insert_self ..) i (sub m)).mpr (mem_filter.mp t).2⟩⟩
    · simp [Graph.nbr,m]
  have comp : Relabel G.compl J.compl (H \ X) id :=
    ⟨fun _ _ _ _ h => h,fun _ hi _ hj => and_congr Iff.rfl
      (not_congr (q.edge _ (mem_sdiff.mp hi).1 _ (mem_sdiff.mp hj).1))⟩
  have tc := comp.triangles
  rw [image_id] at tc
  have thin : ∀ u ⊆ H, (J.tri u ↔ G.tri u) ∧
      (J.hasEdge (u ∩ X) ↔ G.hasEdge (u ∩ X)) := by
    intro u h
    have t := (q.sub h).triangles
    have l := (q.sub (Subset.trans (show u ∩ X ⊆ u from inter_subset_left) h)).forbidden (k:=2)
    rw [image_id] at t
    rw [image_id,free_two_iff,free_two_iff] at l
    exact ⟨t,not_iff_not.mp l⟩
  rw [initial_mem]
  constructor
  · rintro ⟨_,⟨_,_,legal',degrees⟩,cost⟩
    have small : J.legal (insert x H) := legal_sub (insert_subset_insert x sub) legal'
    obtain ⟨no,hit⟩ := (one_new ad out nbr).mp small
    refine ⟨?_,mt tc.mpr no,cost,?_⟩
    · intro i hi u m
      have l : (J.nbr s i).card = H.card := (old i hi).trans u
      exact saturated (G:=J) degrees (subset_insert ..) (mem_insert_self ..) n
        (sub hi) l ((attach_row off G i).1.mpr m)
    · intro u hu c t
      exact (thin u hu).2.mp (hit _ hu c (mt (thin u hu).1.mp t))
  · rintro ⟨full,no,cost,hit⟩
    refine ⟨b,⟨Subset.trans b sub,nv,?_⟩,cost⟩
    have no' : ¬J.compl.tri (H \ J.nbr H x) := by rw [nbr,tc]; exact no
    have hit' : ∀ u ⊆ H, u.card = 6 → ¬J.tri u → J.hasEdge (u ∩ J.nbr H x) := by
      intro u hu c t
      rw [nbr]
      exact (thin u hu).2.mpr (hit _ hu c (mt (thin u hu).1.mpr t))
    have full' : ∀ i ∈ H, (J.nbr s i).card = H.card → ¬J.adj x i :=
      fun i hi l w => full i hi ((old i hi).symm.trans l) ((attach_row off G i).1.mp w)
    obtain ⟨p,y,w,d⟩ := add_missed_vertex ad hv n eq xv no' hit' (by rwa [nbr]) full'
    exact ⟨⟨p,y,w⟩,d⟩
end

end A404254Lean.Graph
