import A404254Lean.Initial

/-! Adding the centre. Even with two extra vertices a six-set
away from the centre contains at least four original neighbours. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t X : Vertices} {v x : ℕ}

theorem alpha_insert_iff (hv : v ∉ s) :
    G.alphaLE (insert v s) 3 ↔ G.alphaLE s 3 ∧ ¬G.compl.tri (s \ G.nbr s v) := by
  rw [no_independent_four,free_insert_iff,comp_nbr_eq hv,free_three_iff,no_independent_four]

theorem no_three_small (G : Graph) (b : s.card ≤ 2) : ¬G.compl.tri s :=
  fun h => (show s.card < 3 from b.trans_lt (by decide)).not_ge (tri_size h)

theorem add_center (a : G.admissible (G.nbr s v)) (hv : v ∉ s)
    (b : (s \ G.nbr s v).card ≤ 2)
    (f : G.free s 5) (i : G.alphaLE s 3) (p : G.hits s 7) :
    G.free (insert v s) 5 ∧ G.alphaLE (insert v s) 3 ∧ G.hits (insert v s) 7 := by
  refine ⟨free_insert_iff.mpr ⟨f,a.1⟩,(alpha_insert_iff hv).mpr ⟨i,no_three_small G b⟩,
    (hits_insert_iff hv).mpr ⟨p,?_⟩⟩
  intro u hu c _
  have ss : G.nbr u v ⊆ G.nbr s v :=
    fun _ h => mem_filter.mpr ⟨hu (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have d : u \ G.nbr u v ⊆ s \ G.nbr s v := by
    intro j hj
    obtain ⟨z,w⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨hu z,fun k => w (mem_filter.mpr ⟨z,(mem_filter.mp k).2⟩)⟩
  by_contra h
  have := a.2.1 _ ss (indep_no_edge.mpr h)
  have := card_le_card d
  rw [card_sdiff_of_subset (G.nbr_subset u v)] at this
  omega

theorem center_initial (a : G.admissible s) (hv : v ∉ s) (e : G.nbr s v = s) :
    G.free (insert v s) 5 ∧ G.alphaLE (insert v s) 3 ∧ G.hits (insert v s) 7 ∧
    ∀ i ∈ insert v s, (G.nbr (insert v s) i).card ≤ s.card := by
  have f : G.free s 5 := fun t h c => (a.1 _ h c).trans (by decide)
  obtain ⟨f',i',p'⟩ := add_center (G:=G) (v:=v) (s:=s) (by rwa [e]) hv
    (by simp [e]) f a.2.1 a.2.2
  refine ⟨f',i',p',?_⟩
  intro i hi
  have d := G.card_nbr_add_miss hi
  rw [card_insert_of_notMem hv] at d
  omega

theorem one_new (a : G.admissible s) (hx : x ∉ s) (e : G.nbr s x = X) :
    (G.free (insert x s) 5 ∧ G.alphaLE (insert x s) 3 ∧ G.hits (insert x s) 7) ↔
    ¬G.compl.tri (s \ X) ∧
      ∀ u ⊆ s, u.card = 6 → ¬G.tri u → G.hasEdge (u ∩ X) := by
  have f : G.free s 5 := fun t h c => (a.1 _ h c).trans (by decide)
  have h := free_sub (G.nbr_subset s x) a.1
  have b : ∀ u ⊆ s, G.nbr u x = u ∩ X := by
    intro u hu
    rw [← e]
    ext i
    by_cases hi : i ∈ u
    · simp [nbr,hi,hu hi]
    · simp [nbr,hi]
  rw [free_insert_iff,and_iff_right f,and_iff_right h,alpha_insert_iff hx,
    and_iff_right a.2.1,hits_insert_iff hx,and_iff_right a.2.2,e]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro u
  apply forall_congr'
  intro hu
  rw [b u hu]

theorem one_center (a : G.admissible s) (hx : x ∉ s) (hv : v ∉ insert x s)
    (e : G.nbr (insert x s) v = s) (d : ¬G.compl.tri (s \ G.nbr s x))
    (q : ∀ u ⊆ s, u.card = 6 → ¬G.tri u → G.hasEdge (u ∩ G.nbr s x)) :
    G.free (insert v (insert x s)) 5 ∧ G.alphaLE (insert v (insert x s)) 3 ∧
    G.hits (insert v (insert x s)) 7 := by
  obtain ⟨f,i,p⟩ := (one_new a hx rfl).mpr ⟨d,q⟩
  apply add_center _ hv _ f i p
  · rwa [e]
  · rw [e,card_sdiff_of_subset (subset_insert ..),card_insert_of_notMem hx]
    omega

end A404254Lean.Graph
