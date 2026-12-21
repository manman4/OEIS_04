import A401266Lean.FourPartners

/-! After the exchange only the fixed point has degree one, and the new point has degree four. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace NineCore
variable {S D P : Points} {b z : ℕ} (g : NineCore S H b D P)
include g

theorem outside_degree (h : System V H) (hx : x ∈ P) (ny : y ∉ S)
    (hc : (restrict H (insert y (S.erase x))).card = 13) (zs : z ∈ S) (zn : z ∉ P) :
    degree (restrict H (insert y (S.erase x))) z = degree (restrict H S) z + 1 := by
  let W := S.erase x
  let L := restrict H (insert y W)
  have zx : z ≠ x := fun e => zn (e.symm ▸ hx)
  have zy : z ≠ y := fun e => ny (e ▸ zs)
  have old := (h.restrictTo S).degree_erase zx
  have no : z ∉ neighbors (restrict H S) S x := by
    intro hm
    obtain ⟨t,ht,xt,zt⟩ := ((h.restrictTo S).neighbor_iff zx).mp hm
    rcases g.side zs zn with rfl|zd
    · have pos : 0 < degree (restrict H S) z := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,zt⟩⟩
      exact (Nat.ne_of_gt pos) g.zero
    · have ne : t ≠ D := fun e => (g.parts hx).2.1 (e ▸ xt)
      exact disjoint_left.mp (g.iso.2 t ht ne) zd zt
  rw [if_neg no,Nat.add_zero,restrict_again _ (erase_subset _ _)] at old
  have out := (g.outside_pairs h hx ny hc).2.2
  have hit : z ∈ (row H W y).biUnion id :=
    (mem_sdiff.mp (show z ∈ (row H W y).biUnion id \ P by
      rw [out]; exact mem_sdiff.mpr ⟨zs,zn⟩)).1
  obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hit
  have adj : z ∈ neighbors L (insert y W) y :=
    ((h.restrictTo (insert y W)).neighbor_iff zy).mpr ⟨insert y p,
      mem_restrict.mpr ⟨(mem_row.mp hp).2.2,insert_subset_insert _ (mem_row.mp hp).1⟩,
      mem_insert_self _ _,mem_insert_of_mem hz⟩
  have new := (h.restrictTo (insert y W)).degree_erase zy
  rw [if_pos adj,restrict_again _ (erase_subset _ _),
    erase_insert (fun hy => ny (mem_erase.mp hy).2)] at new
  exact new.symm.trans (congrArg (· + 1) old)

theorem inside_degree (h : System V H) (hx : x ∈ P) (ny : y ∉ S)
    (zp : z ∈ P) (zx : z ≠ x) :
    let d := degree (restrict H (insert y (S.erase x))) z
    3 ≤ d ∧ d ≤ 4 := by
  have zy : z ≠ y := fun e => ny (e ▸ (g.parts zp).1)
  have old := (h.restrictTo S).degree_erase zx
  have new := (h.restrictTo (insert y (S.erase x))).degree_erase zy
  have adj : z ∈ neighbors (restrict H S) S x := by
    have hp : ({x,z} : Points) ∈ P.powersetCard 2 :=
      mem_powersetCard.mpr ⟨insert_subset hx (singleton_subset_iff.mpr zp),
        card_eq_two.mpr ⟨_,_,zx.symm,rfl⟩⟩
    by_contra hn
    have miss : ({x,z} : Points) ∈ unused (restrict H P) P := by
      refine mem_filter.mpr ⟨hp,?_⟩
      intro t ht he
      obtain ⟨ht,tp⟩ := mem_restrict.mp ht
      exact hn (((h.restrictTo S).neighbor_iff zx).mpr ⟨t,
        mem_restrict.mpr ⟨ht,fun _ hz => (g.parts (tp hz)).1⟩,he (by simp),he (by simp)⟩)
    rw [g.used] at miss
    exact notMem_empty _ miss
  rw [if_pos adj,restrict_again _ (erase_subset _ _),g.reg _ zp] at old
  rw [restrict_again _ (erase_subset _ _),erase_insert (fun hy => ny (mem_erase.mp hy).2)] at new
  dsimp only
  split at new <;> omega

theorem impossible_swap (h : System V H) (hx : x ∈ P) (ny : y ∉ S)
    (hc : (restrict H (insert y (S.erase x))).card = 13)
    (ha : alpha (insert y (S.erase x)) (restrict H (insert y (S.erase x))) ≤ 7) : False := by
  let S' := insert y (S.erase x)
  let L := restrict H S'
  have sc : S'.card = 13 := by
    unfold S'
    rw [card_insert_of_notMem (fun h => ny (mem_erase.mp h).2),
      card_erase_of_mem (g.parts hx).1,g.order]
  have dy : degree L y = 4 := g.new_degree h hx ny hc
  have only (w : ℕ) (hw : w ∈ S') (dw : degree L w = 1) : w = b := by
    rcases mem_insert.mp hw with rfl|he
    · omega
    obtain ⟨ne,ws⟩ := mem_erase.mp he
    change degree (restrict H (insert y (S.erase x))) w = 1 at dw
    by_cases wp : w ∈ P
    · have le := (g.inside_degree h hx ny wp ne).1
      omega
    rcases g.side ws wp with eq|wd
    · exact eq
    rw [g.outside_degree h hx ny hc ws wp,g.iso.one wd] at dw
    omega
  have sy := h.restrictTo S'
  rcases sy.thirteen_regular_or_isolated sc ha hc with reg|⟨t,hi⟩
  · have three : degree L y = 3 := reg y (mem_insert_self _ _)
    omega
  have sub : t ⊆ {b} := fun w hw => mem_singleton.mpr (only _ (sy.inside _ hi.1 hw) (hi.one hw))
  have le := card_le_card sub
  rw [sy.triple _ hi.1,card_singleton] at le
  omega

end NineCore

end A401266Lean
