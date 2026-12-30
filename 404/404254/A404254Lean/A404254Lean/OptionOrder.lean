import A404254Lean.Supply
import A404254Lean.NextOption

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

def weight (H X : Vertices) := (X ∩ H).card

def ordered (H : Vertices) (L : List Vertices) : Prop :=
  L.Pairwise fun X Y => weight H X ≤ weight H Y

def byCost (H : Vertices) (L : List Vertices) : List Vertices :=
  L.mergeSort (fun a b => decide (weight H a ≤ weight H b))

theorem byCost_perm (H : Vertices) (L : List Vertices) : (byCost H L).Perm L :=
  List.mergeSort_perm _ _

theorem byCost_ordered (H : Vertices) (L : List Vertices) : ordered H (byCost H L) := by
  unfold ordered byCost
  have a := List.pairwise_mergeSort (le:=fun a b => decide (weight H a ≤ weight H b))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
    (by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => le_total _ _) L
  simpa using a

theorem first_option {L : List Vertices} {f : ℕ → Vertices} (r : u.Nonempty)
    (a : ∀ i ∈ u, f i ∈ L) :
    ∃ x ∈ u, ∃ pre tail : List Vertices, L = pre ++ f x :: tail ∧
      ∀ i ∈ u, f i ∈ f x :: tail := by
  induction L with
  | nil =>
    obtain ⟨x,m⟩ := r
    simp at a
    exact absurd m (a x)
  | cons b l ih =>
    by_cases e : ∃ x ∈ u, f x = b
    · obtain ⟨x,h,rfl⟩ := e
      exact ⟨x,h,[],l,rfl,a⟩
    · obtain ⟨x,h,p,q,d,z⟩ := ih fun i m =>
        (List.mem_cons.mp (a i m)).resolve_left (fun eq => e ⟨i,m,eq⟩)
      exact ⟨x,h,b :: p,q,by simp [d],z⟩

theorem suffix_order {X : Vertices} {p l : List Vertices} (a : ordered H (p ++ X :: l)) :
    ordered H (X :: l) ∧ ∀ Y ∈ X :: l, weight H X ≤ weight H Y := by
  have b := (List.pairwise_append.mp a).2.1
  refine ⟨b,?_⟩
  intro Y hy
  rcases List.mem_cons.mp hy with rfl|m
  · exact le_rfl
  · exact (List.pairwise_cons.mp b).1 Y m

def optionsAfter (x : ℕ) (L : List Vertices) (keep : Vertices → Bool) :=
  (L.flatMap fun Y => [insert x Y,Y]).filter keep

theorem option_iff {L : List Vertices} {keep : Vertices → Bool} {Y : Vertices} :
    Y ∈ optionsAfter x L keep ↔
      (∃ X ∈ L, Y = insert x X ∨ Y = X) ∧ keep Y = true := by
  simp [optionsAfter]

theorem option_order {L : List Vertices} (a : ordered H L) (off : x ∉ H)
    (keep : Vertices → Bool) : ordered H (optionsAfter x L keep) := by
  have e : ∀ Y, weight H (insert x Y) = weight H Y := by
    intro Y
    have d : insert x Y ∩ H = Y ∩ H := by
      ext i
      by_cases q : i = x
      · subst i
        simp [off]
      · simp [q]
    simp [weight,d]
  apply List.Pairwise.sublist (List.filter_sublist ..)
  apply List.pairwise_flatMap.mpr
  constructor
  · intro Y _
    simp [e]
  · refine List.Pairwise.imp ?_ a
    intro Y Z l A ma B mb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ma mb
    rcases ma with rfl|rfl <;> rcases mb with rfl|rfl <;> simpa only [e] using l

theorem next_present {L : List Vertices} {keep : Vertices → Bool}
    (b : G.nbr s y ∈ L) (k : keep (G.nbr (insert x s) y) = true) :
    G.nbr (insert x s) y ∈ optionsAfter x L keep := by
  refine option_iff.mpr ⟨⟨_,b,?_⟩,k⟩
  rw [next_type]
  split <;> simp

end A404254Lean.Graph
