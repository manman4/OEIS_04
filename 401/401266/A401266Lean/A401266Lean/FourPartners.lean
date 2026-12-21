import A401266Lean.NineCore

/-! The four new pairs after a swap each use a different point outside the complete nine-point subsystem. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace NineCore
variable {S D P : Points} {b : ℕ} (g : NineCore S H b D P)
include g

theorem new_degree (h : System V H) (hx : x ∈ P) (ny : y ∉ S)
    (hc : (restrict H (insert y (S.erase x))).card = 13) :
    degree (restrict H (insert y (S.erase x))) y = 4 := by
  have old := (h.restrictTo S).erase_count x
  rw [restrict_again _ (erase_subset _ _),g.reg x hx,g.size] at old
  have new := (h.restrictTo (insert y (S.erase x))).erase_count y
  rw [restrict_again _ (erase_subset _ _),erase_insert (fun hy => ny (mem_erase.mp hy).2),hc] at new
  omega

theorem outside_pairs (h : System V H) (hx : x ∈ P) (ny : y ∉ S)
    (hc : (restrict H (insert y (S.erase x))).card = 13) :
    let R := row H (S.erase x) y
    R.card = 4 ∧ (∀ p ∈ R, (p \ P).card = 1) ∧ (R.biUnion id) \ P = S \ P := by
  let W := S.erase x
  let R := row H W y
  have nw : y ∉ W := fun hm => ny (mem_erase.mp hm).2
  have ps : P ⊆ S := fun _ hz => (g.parts hz).1
  have nyp : y ∉ P := fun hm => ny (ps hm)
  have count : R.card = 4 := by
    have e : row (restrict H (insert y W)) W y = R := by
      ext p
      rw [mem_row,mem_row,mem_restrict]
      exact ⟨fun m => ⟨m.1,m.2.1,m.2.2.1⟩,
        fun m => ⟨m.1,m.2.1,m.2.2,insert_subset_insert _ m.1⟩⟩
    have deg := (h.restrictTo (insert y W)).row_degree y
    rw [erase_insert nw,e] at deg
    exact deg.trans (g.new_degree h hx ny hc)
  have pos (p : Points) (hp : p ∈ R) : 1 ≤ (p \ P).card := by
    have ns : ¬ p ⊆ P := by
      intro sub
      have ep : p ∈ row H P y := mem_row.mpr ⟨sub,(mem_row.mp hp).2⟩
      have used : p ∈ unused (restrict H P) P := mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨sub,(mem_row.mp hp).2.1⟩,(h.row_unused nyp ep).2⟩
      rw [g.used] at used
      exact notMem_empty _ used
    obtain ⟨z,hz,zn⟩ := not_subset.mp ns
    exact card_pos.mpr ⟨z,mem_sdiff.mpr ⟨hz,zn⟩⟩
  let F := fun p : Points => p \ P
  have dis : (R : Set Points).PairwiseDisjoint F := by
    intro p hp q hq ne
    exact disjoint_left.mpr fun _ za zb => disjoint_left.mp (h.row_matching nw hp hq ne)
      (mem_sdiff.mp za).1 (mem_sdiff.mp zb).1
  have eq : (R.biUnion id) \ P = R.biUnion F := by
    ext z
    simp only [mem_sdiff,mem_biUnion,id_eq,F]
    grind
  have sub : R.biUnion F ⊆ S \ P := by
    intro z hz
    obtain ⟨p,hp,hm⟩ := mem_biUnion.mp hz
    exact mem_sdiff.mpr ⟨(mem_erase.mp ((mem_row.mp hp).1 (mem_sdiff.mp hm).1)).2,
      (mem_sdiff.mp hm).2⟩
  have cap : (S \ P).card = 4 := by rw [card_sdiff_of_subset ps,g.order,g.nine]
  have le := sum_le_sum pos
  rw [sum_const_nat (m:=1) (fun _ _ => rfl),count] at le
  have ee : R.biUnion F = S \ P := eq_of_subset_of_card_le sub (by
    rw [cap,card_biUnion dis]
    exact le)
  refine ⟨count,?_,eq.trans ee⟩
  intro p hp
  by_contra hn
  have lt := sum_lt_sum pos ⟨p,hp,lt_of_le_of_ne (pos _ hp) (Ne.symm hn)⟩
  rw [sum_const_nat (m:=1) (fun _ _ => rfl),count] at lt
  have bound := card_le_card sub
  rw [card_biUnion dis,cap] at bound
  change (∑ p ∈ R, (p \ P).card) ≤ 4 at bound
  omega

end NineCore

end A401266Lean
