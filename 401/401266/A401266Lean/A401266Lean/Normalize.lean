import A401266Lean.Consequences

/-! The normalized (3,2,2) obstruction for the three rows of length five. -/

namespace A401266Lean.Rows
open Finset

def col (a b x : ℕ) := (a*x+b)%5

theorem normalize_three : ∀ X ∈ (range 5).powersetCard 3,
    ∃ a ∈ range 5, ∃ b ∈ range 5, a ≠ 0 ∧ X.image (col a b) = {4,0,1} := by
  decide +kernel

theorem forced_rows : ∀ Y ∈ (range 5).powersetCard 2, ∀ Z ∈ (range 5).powersetCard 2,
    follows {4,0,1} Y → follows Y Z → noColumn {4,0,1} Y Z →
    Y = {4,1} ∧ Z = {2,3} ∧ ¬ follows Z {4,0,1} := by
  decide +kernel

theorem affine_obstruction {X Y Z : Points} (hx : X ∈ (range 5).powersetCard 3)
    (hy : Y ∈ (range 5).powersetCard 2) (hz : Z ∈ (range 5).powersetCard 2)
    (hxy : follows X Y) (hyz : follows Y Z) (hc : noColumn X Y Z) : ¬ follows Z X := by
  obtain ⟨a,ha,b,hb,hn,he⟩ := normalize_three X hx
  let g := col a b
  have law := affine_midpoint a ha hn b hb
  have inj : Set.InjOn g (range 5 : Finset ℕ) :=
    fun x h y k => (law x h y k).1.mp
  have map2 : ∀ W ∈ (range 5).powersetCard 2, W.image g ∈ (range 5).powersetCard 2 := by
    intro W hw
    obtain ⟨hs,h2⟩ := mem_powersetCard.mp hw
    refine mem_powersetCard.mpr ⟨?_, (card_image_of_injOn (inj.mono hs)).trans h2⟩
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 5))
  have pres : ∀ U ⊆ range 5, ∀ W ⊆ range 5, follows U W → follows (U.image g) (W.image g) := by
    intro U hu W hw h x h1 y h2 hn' hh
    obtain ⟨u,hu',rfl⟩ := mem_image.mp h1
    obtain ⟨v,hv',rfl⟩ := mem_image.mp h2
    obtain ⟨w,hw',eq⟩ := mem_image.mp hh
    have eq' : g w = g (mid u v) := eq.trans (law u (hu hu') v (hu hv')).2
    have ew := inj (hw hw') (show mid u v ∈ range 5 from
      mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 5))) eq'
    exact h u hu' v hv' (fun e => hn' (congrArg g e)) (ew ▸ hw')
  have sx := (mem_powersetCard.mp hx).1
  have sy := (mem_powersetCard.mp hy).1
  have sz := (mem_powersetCard.mp hz).1
  have nc : noColumn (X.image g) (Y.image g) (Z.image g) := by
    intro x hx' hy' hz'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx'
    obtain ⟨v,hv,ev⟩ := mem_image.mp hy'
    obtain ⟨w,hw,ew⟩ := mem_image.mp hz'
    exact hc u hu ((inj (sy hv) (sx hu) ev) ▸ hv) ((inj (sz hw) (sx hu) ew) ▸ hw)
  intro hzx
  have h1 := pres X sx Y sy hxy
  have h3 := pres Z sz X sx hzx
  change X.image g = _ at he
  rw [he] at h1 h3 nc
  exact (forced_rows _ (map2 Y hy) _ (map2 Z hz) h1 (pres Y sy Z sz hyz) nc).2.2 h3

end A401266Lean.Rows
