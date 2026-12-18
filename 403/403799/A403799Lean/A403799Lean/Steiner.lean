import A403799Lean.Decomposition

/-! Rooted Steiner systems: old pairs are partitioned between triples
and the matching, new pairs are covered by the matching exactly once. -/
namespace A403799
open Finset
variable {n k : ℕ} (c : Coloring n k)

lemma incident_triangle {p : PairSet n} (h : Cherry c p) (v : Fin n) :
    ((triEdges p).filter (v ∈ ·)).card = if v ∈ support p then 2 else 0 := by
  by_cases hv : v ∈ support p
  · rw [if_pos hv]
    have eq : (triEdges p).filter (v ∈ ·) =
        ((support p).erase v).image (fun x => ({v,x} : Finset (Fin n))) := by
      ext e
      constructor
      · intro he
        obtain ⟨ha,hb⟩ := mem_filter.mp he
        obtain ⟨sub,h2⟩ := mem_powersetCard.mp ha
        obtain ⟨x,hx,rfl⟩ := mem_image.mp (star_mem.mpr ⟨hb,h2⟩)
        exact mem_image.mpr ⟨x,mem_erase.mpr ⟨(mem_erase.mp hx).1,sub (by simp)⟩,rfl⟩
      · intro he
        obtain ⟨x,hx,rfl⟩ := mem_image.mp he
        obtain ⟨hne,hx⟩ := mem_erase.mp hx
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption,by simp [hne.symm]⟩,by simp⟩
    rw [eq,card_image_iff.mpr,card_erase_of_mem hv,h.2]
    · intro x hx y _ e
      change x ∈ (support p).erase v at hx
      change ({v,x} : Finset (Fin n)) = {v,y} at e
      have z : x ∈ ({v,y} : Finset (Fin n)) := by rw [← e]; simp
      simpa [(mem_erase.mp hx).1] using z
  · rw [if_neg hv,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨ha,hb⟩ := mem_filter.mp he
    exact hv ((mem_powersetCard.mp ha).1 hb)

lemma outside_parity (hn : 4 ≤ n) (hc : Valid c) (v : Fin n) :
    ((outside c).filter (v ∈ ·)).card +
    2*((allCherries c).filter (fun p => v ∈ support p)).card = n-1 := by
  have sub : covered c ⊆ edges univ := by
    intro e he
    obtain ⟨p,_,h⟩ := mem_biUnion.mp he
    exact powersetCard_mono (subset_univ _) h
  have eq : (edges (univ : Finset (Fin n))).filter (v ∈ ·) = star v := by
    ext e; simp [star_mem,edges,and_comm]
  let f := fun e : Finset (Fin n) => if v ∈ e then 1 else 0
  have aux : ∀ s : PairSet n, ∑ e ∈ s, f e = (s.filter (v ∈ ·)).card := by
    intro s; simp [f]
  have a := sum_sdiff sub (f := f)
  rw [aux,aux (edges univ),eq,star_card,covered,sum_biUnion (triangle_disjoint c hn hc)] at a
  have per : ∀ p ∈ allCherries c, ∑ e ∈ triEdges p, f e = if v ∈ support p then 2 else 0 := by
    intro p hp
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hp
    rw [aux,incident_triangle c (center_cherry h)]
  rw [sum_congr rfl per,← sum_filter] at a
  simpa [outside,covered,mul_comm] using a

lemma outside_degrees : ∑ v, ((outside c).filter (v ∈ ·)).card = 2*(outside c).card := by
  simp only [card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  calc
    _ = ∑ _e ∈ outside c, 2 := by
      apply sum_congr rfl
      intro e he
      rw [← sum_filter]
      simpa using (mem_powersetCard.mp (mem_sdiff.mp he).1).2
    _ = _ := by simp [mul_comm]

/-- In the rooted representation each non-root pair lies either in
one ordinary triple or in one matching edge, never both. -/
def Rooted (P : Finset (PairSet 14)) (M : PairSet 14) : Prop :=
  (∀ p ∈ P, (support p).card = 3) ∧
  Set.PairwiseDisjoint (↑P : Set (PairSet 14)) triEdges ∧
  M = edges (univ : Finset (Fin 14)) \ P.biUnion triEdges ∧
  (∀ v, (M.filter (v ∈ ·)).card = 1)

theorem rooted_of_twelve {f : Coloring 14 12} (hf : Valid f) :
    (allCherries f).card = 28 ∧ (outside f).card = 7 ∧ Rooted (allCherries f) (outside f) := by
  have lo := (linear_lower (by decide) hf (by decide)).1
  have eq := outside_total f (by decide) hf
  norm_num [Nat.choose] at eq
  have deg := outside_degrees f
  have pos : ∀ v, 1 ≤ ((outside f).filter (v ∈ ·)).card := by
    intro v
    have a := outside_parity f (by decide) hf v
    omega
  have s := sum_le_sum (s := univ) (fun v _ => pos v)
  rw [deg] at s
  norm_num at s
  refine ⟨by omega,by omega,?_,triangle_disjoint f (by decide) hf,rfl,?_⟩
  · intro p hp
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hp
    exact (center_cherry h).2
  · intro v
    by_contra ne
    have lt := sum_lt_sum (s := univ) (f := fun _ => 1)
      (g := fun v => ((outside f).filter (v ∈ ·)).card) (fun w _ => pos w)
      ⟨v,mem_univ _,lt_of_le_of_ne (pos v) (Ne.symm ne)⟩
    rw [deg] at lt
    norm_num at lt
    omega

end A403799
