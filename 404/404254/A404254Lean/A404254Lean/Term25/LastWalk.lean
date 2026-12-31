import A404254Lean.Term25.Twelve

/-! Weighted suffix search. The result concerns success or failure and does
not require a particular traversal order among ties or a node count. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s H M R P : Vertices} {x y v : ℕ}

noncomputable def marked (F : ℕ → ℕ → Prop) (P : Vertices) (x : ℕ) :=
  P.filter fun y => F x y

theorem mark_step {F : ℕ → ℕ → Prop} (sym : ∀ i j, F i j ↔ F j i) (h : y ∉ P) :
    marked F (insert y P) x = (if F y x then insert y (marked F P x) else marked F P x) ∧
      (marked F (insert y P) x).erase y = marked F P x := by
  have o : y ∉ marked F P x := fun e => h (mem_filter.mp e).1
  unfold marked
  rw [filter_insert,sym x y]
  split <;> simp [show y ∉ P.filter (fun i => F x i) from o]

theorem marks (b : Bad G s) (d : Band G s) (n : s.card = 25)
    (a : Unavoidable G s) (m : v ∈ lowSet G s) (u : x ∈ G.nbr s v)
    (p : P ⊆ G.nbr s v) (pos neg : ℕ → ℕ → Prop)
    (e : ∀ y ∈ P, pos x y → G.adj x y)
    (g : ∀ y ∈ P, neg x y → y ≠ x ∧ ¬G.adj x y) :
    let w := (G.nbr (G.miss s v) x).card
    (marked pos P x).card ≤ 12 - w ∧ (marked neg P x).card ≤ w - 1 := by
  apply final_window b d n a m u
  · intro y j
    obtain ⟨t,l⟩ := mem_filter.mp j
    exact mem_filter.mpr ⟨p t,e y t l⟩
  intro y j
  obtain ⟨t,l⟩ := mem_filter.mp j
  exact mem_filter.mpr ⟨p t,g y t l⟩

def WeightedStep (G : Graph) (H M R : Vertices) (x : ℕ) :=
  let w := (G.nbr M x).card
  let W := weight G M (H \ R)
  let C := G.supply M M 13
  Step G H M R x ∧ W + (12 - (H \ R).card) * w ≤ C ∧
    ∀ y ∈ R, W + (11 - (H \ R).card) * w + (G.nbr M y).card ≤ C

def ByWeight (G : Graph) (H M : Vertices) (key : ℕ → ℕ) :=
  ∀ x ∈ H, ∀ y ∈ H, key x ≤ key y → (G.nbr M x).card ≤ (G.nbr M y).card

theorem Frame.weighted (w : Frame G H M) (cost : weight G M H ≤ G.supply M M 13)
    (p : R ⊆ H) {key : ℕ → ℕ} (sort : ByWeight G H M key) :
    ∃ xs : List ℕ, xs.length = R.card ∧ Walk key (WeightedStep G H M) 0 R xs := by
  have keep : ∀ S ⊆ R, ∀ x ∈ S, (∀ y ∈ S, key x ≤ key y) → WeightedStep G H M S x := by
    intro S l x j g
    have u := Subset.trans l p
    have eq : H \ (H \ S) = S := by
      ext i
      have t : i ∈ S → i ∈ H := fun a => u a
      simp only [mem_sdiff]
      tauto
    have b : ∀ y ∈ H \ (H \ S), (G.nbr M x).card ≤ (G.nbr M y).card := by
      rw [eq]
      exact fun _ h => sort x (u j) _ (u h) (g _ h)
    obtain ⟨a,c⟩ := stop_rule sdiff_subset w.size cost b
    rw [eq] at c
    exact ⟨w.step u j,a _ le_rfl,fun y h => c y h _ le_rfl⟩
  obtain ⟨xs,h⟩ := sorted_walk (k:=0) keep (Subset.refl R) (fun _ _ => Nat.zero_le _)
  exact ⟨xs,h.order.2.2.1,h⟩

theorem weight_order (G : Graph) (H M : Vertices) :
    ByWeight G H M (fun i => (G.nbr M i).card) :=
  fun _ _ _ _ h => h

end A404254Lean.Term25
