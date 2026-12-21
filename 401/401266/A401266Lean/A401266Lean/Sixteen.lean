import A401266Lean.LeaveStar

/-! In a hypothetical order-sixteen system with independence number at most
six, every nontrivial component of the leave is an edge or a three-leaf star.
The edge count forces at least one star. -/

namespace A401266Lean
open Finset

variable {V : Points} {H : Family} {x a b c : ℕ}

theorem BadSixteen.congruences (bad : BadSixteen V H) :
    (unused H V).card % 3 = 0 ∧
      ∀ x ∈ V, (Graph.adj (unused H V) V x).card % 2 = 1 := by
  constructor
  · have he := bad.sys.pair_count
    rw [bad.size,show Nat.choose 16 2 = 120 by decide] at he
    omega
  · intro y hy
    have hd := bad.sys.degree_bound hy
    rw [bad.sys.leave_adj hy,bad.sys.unused_degree hy,bad.size]
    rw [bad.size] at hd
    omega

theorem BadSixteen.branch (bad : BadSixteen V H) :
    ∃ x ∈ V, 3 ≤ (Graph.adj (unused H V) V x).card := by
  obtain ⟨hm,hd⟩ := bad.congruences
  by_contra! hn
  have one : ∀ y ∈ V, degree (unused H V) y = 1 := by
    intro y hy
    rw [← Graph.adj_card (G := unused H V) (V := V) (filter_subset _ _)]
    have := hn y hy
    have := hd y hy
    omega
  have two : ∀ t ∈ unused H V, (t ∩ V).card = 2 := by
    intro t ht
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
    rwa [inter_eq_left.mpr ht]
  have hs := degree_sum_on (unused H V) V
  rw [sum_const_nat one,sum_const_nat two,bad.size] at hs
  omega

theorem BadSixteen.exact_neighbors (bad : BadSixteen V H)
    (xa : Link V H x a) (xb : Link V H x b) (xc : Link V H x c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Graph.adj (unused H V) V x = {a,b,c} := by
  apply Subset.antisymm _ (insert_subset xa.adj
    (insert_subset xb.adj (singleton_subset_iff.mpr xc.adj)))
  intro y hy
  by_cases ya : y = a
  · simp [ya]
  by_cases yb : y = b
  · simp [yb]
  have he := bad.sys.same_third ab (bad.leaves (Graph.mem_adj.mp hy).2 xa xb ya yb ab)
    (bad.leaves xc xa xb ac.symm bc.symm ab)
  simp [he]

theorem BadSixteen.degree_cases (bad : BadSixteen V H) (hx : x ∈ V) :
    (Graph.adj (unused H V) V x).card = 1 ∨ (Graph.adj (unused H V) V x).card = 3 := by
  have ho := bad.congruences.2 x hx
  by_cases hl : 3 ≤ (Graph.adj (unused H V) V x).card
  · obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hl
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp hc
    have had (y : ℕ) (hy : y ∈ ({a,b,c} : Points)) : Link V H x y :=
      (Graph.mem_adj.mp (ht hy)).2
    right
    rw [bad.exact_neighbors (had a (by simp)) (had b (by simp)) (had c (by simp)) ab ac bc]
    exact card_eq_three.mpr ⟨_,_,_,ab,ac,bc,rfl⟩
  · omega

theorem BadSixteen.leaf (bad : BadSixteen V H)
    (xa : Link V H x a) (xb : Link V H x b) (xc : Link V H x c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Graph.adj (unused H V) V a = {x} := by
  apply Subset.antisymm _ (singleton_subset_iff.mpr xa.flip.adj)
  intro y hy
  have ay : Link V H a y := (Graph.mem_adj.mp hy).2
  by_contra hn
  have xy : x ≠ y := (Ne.symm (show y ≠ x by simpa using hn))
  by_cases by' : b = y
  · exact bad.no_path xa xc ay ac xy (by rw [← by']; exact bc.symm)
  · exact bad.no_path xa xb ay ab xy by'

theorem BadSixteen.star (bad : BadSixteen V H) :
    ∃ x ∈ V, ∃ T : Points, T ∈ H ∧ Graph.adj (unused H V) V x = T ∧
      ∀ y ∈ T, Graph.adj (unused H V) V y = {x} := by
  obtain ⟨x,hx,h3⟩ := bad.branch
  have hc := (bad.degree_cases hx).resolve_left (by omega)
  obtain ⟨a,b,c,ab,ac,bc,he⟩ := card_eq_three.mp hc
  have had (y : ℕ) (hy : y ∈ ({a,b,c} : Points)) : Link V H x y :=
    (Graph.mem_adj.mp (he.symm ▸ hy : y ∈ Graph.adj (unused H V) V x)).2
  have xa := had a (by simp)
  have xb := had b (by simp)
  have xc := had c (by simp)
  refine ⟨x,hx,_,bad.leaves xa xb xc ab ac bc,he,?_⟩
  intro y hy
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with hy|hy|hy <;> subst y
  · exact bad.leaf xa xb xc ab ac bc
  · exact bad.leaf xb xa xc ab.symm bc ac
  · exact bad.leaf xc xa xb ac.symm bc.symm ab

end A401266Lean
