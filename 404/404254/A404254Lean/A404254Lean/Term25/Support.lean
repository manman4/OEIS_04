import A404254Lean.Term25.Result

/-! Auxiliary enumeration invariants. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s X W D H I : Vertices} {v x y : ℕ}

theorem add_last (h : v ∉ s) (p : X ⊆ s) (G : Graph) :
    Relabel G (G.attach v X) s id ∧ (G.attach v X).nbr s v = X ∧
    ((G.attach v X).free (insert v s) 5 ↔ G.free s 5 ∧ G.free X 4) := by
  have r := attach_old h X G
  have e := attach_nbr h p G
  refine ⟨r,e,?_⟩
  rw [free_insert_iff,e]
  exact and_congr (by simpa using (r.forbidden (k:=5)))
    (by simpa using ((r.sub p).forbidden (k:=4)))

theorem retain_classes {α : Type} [DecidableEq α] (S : Finset α)
    (canon : α → α) (same : α → α → Prop) (eqv : Equivalence same)
    (sound : ∀ i ∈ S, same i (canon i)) :
    (∀ i ∈ S, ∃ j ∈ S.image canon, same i j) ∧
    ((∀ i ∈ S, ∀ j ∈ S, same i j → canon i = canon j) →
      ∀ i ∈ S, ∀ j ∈ S, same i j ↔ canon i = canon j) := by
  refine ⟨fun i h => ⟨_,mem_image_of_mem canon h,sound i h⟩,?_⟩
  intro unique i h j k
  refine ⟨unique i h j k,?_⟩
  intro e
  exact eqv.trans (sound i h) (by rw [e]; exact eqv.symm (sound j k))

theorem five_suffix {r : ℕ → Vertices} (c : W.card = 5) (m : x ∈ W) (j : y ∈ W)
    (d : x ≠ y) (h : Covers G W D r) (key : ℕ → ℕ) :
    ∃ xs : List ℕ, xs.length = 3 ∧
      Walk key (fun R i => Covers G (insert i (W \ R)) D r) 0 (W \ {x,y}) xs := by
  have sub : ({x,y} : Vertices) ⊆ W := by simp [insert_subset_iff,m,j]
  have k : (W \ {x,y}).card = 3 := by rw [card_sdiff_of_subset sub,c]; simp [d]
  have keep : ∀ R ⊆ W \ {x,y}, ∀ i ∈ R, (∀ l ∈ R, key i ≤ key l) →
      Covers G (insert i (W \ R)) D r :=
    fun _ u _ t _ => h.prefix (insert_subset (mem_sdiff.mp (u t)).1 sdiff_subset)
  obtain ⟨xs,w⟩ := sorted_walk (k:=0) keep (Subset.refl _) (fun _ _ => Nat.zero_le _)
  exact ⟨xs,w.order.2.2.1.trans k,w⟩

theorem four_suffix (h : Inside G H) (u : Four G H I) (key : ℕ → ℕ) :
    (∃ xs : List ℕ, xs.length = 4 ∧
      Walk key (fun R i => ∀ A ⊆ insert i (I \ R), ∀ B ⊆ H \ I,
        A.card + B.card = 8 → ¬G.tri B → strikes G A B) 0 I xs) ∧
    (∀ i ∈ I, ¬G.tri (G.nbr (H \ I) i) ∧ (G.nbr (H \ I) i).card ≤ 7) ∧
    (∀ z ∈ H \ I, (G.nbr (H \ I) z).card + (G.nbr I z).card ≤ 7) := by
  have keep : ∀ R ⊆ I, ∀ i ∈ R, (∀ l ∈ R, key i ≤ key l) →
      ∀ A ⊆ insert i (I \ R), ∀ B ⊆ H \ I, A.card + B.card = 8 → ¬G.tri B → strikes G A B :=
    fun _ p _ t _ _ j _ l => h.shared u (Subset.trans j (insert_subset (p t) sdiff_subset)) l
  obtain ⟨xs,w⟩ := sorted_walk (k:=0) keep (Subset.refl _) (fun _ _ => Nat.zero_le _)
  refine ⟨⟨xs,w.order.2.2.1.trans u.2.1,w⟩,?_,?_⟩
  · exact fun i t => ⟨(h.rows u t).1,(card_le_card
      (filter_subset_filter _ (show H \ I ⊆ H from sdiff_subset))).trans (h.bound i (u.1 t))⟩
  intro z l
  rw [add_comm,deg_split u.1]
  exact h.bound z (mem_sdiff.mp l).1

end A404254Lean.Term25
