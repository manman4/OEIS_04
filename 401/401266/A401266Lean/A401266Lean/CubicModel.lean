import A401266Lean.StarChoice

/-! The internal triples and the graph selected on the twelve remaining
points. These hypotheses suffice for the exchange argument. -/

namespace A401266Lean
open Finset

structure CubicModel (S : Points) (D B : Family) : Prop where
  size : S.card = 12
  graph : D ⊆ S.powersetCard 2
  cubic : ∀ y ∈ S, degree D y = 3
  sys : System S B
  counts : ∀ y ∈ S, degree B y = 2 ∨ degree B y = 3
  free : ∀ t ∈ B, Free D t
  unique : ∀ W ⊆ S, W.card = 4 → Free D W → ∃! t, t ∈ B ∧ t ⊆ W
  seed : ∃ W ⊆ S, W.card = 4 ∧ Free D W

theorem BadSixteen.model {V : Points} {H : Family} (bad : BadSixteen V H) :
    ∃ S D B, CubicModel S D B := by
  obtain ⟨x,T,h⟩ := bad.cut
  obtain ⟨Q,hq,hx,h3,hs⟩ := h.choice
  let S := V \ insert x T
  refine ⟨S,Q.biUnion (row H S),restrict H S,h.twelve,?_,
    fun _ hy => (h.regular hq hy).trans h3,bad.sys.restrictTo S,
    fun _ hy => h.inside_degree hy,fun _ ht => h.block_free hq ht,
    fun _ hw hn hg => h.unique_block hq hx h3 hw hn hg,hs⟩
  intro e he
  obtain ⟨q,_,hr⟩ := mem_biUnion.mp he
  exact (mem_filter.mp hr).1

namespace CubicModel

variable {S W T : Points} {D B : Family} (h : CubicModel S D B)
include h

theorem no_five (hw : W ⊆ S) (hn : W.card = 5) : ¬ Free D W := by
  intro hf
  let A := restrict B W
  have one : ∀ y ∈ W, (A.filter (fun t => y ∉ t)).card = 1 := by
    intro y hy
    have he : W.erase y ⊆ W := erase_subset _ _
    obtain ⟨t,⟨ht,hs⟩,hu⟩ := h.unique _ (he.trans hw)
      (by rw [card_erase_of_mem hy,hn]) (hf.subset he)
    apply card_eq_one.mpr
    refine ⟨t,?_⟩
    ext u
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hm,hn'⟩
      obtain ⟨hb,hs'⟩ := mem_restrict.mp hm
      exact hu _ ⟨hb,fun z hz => mem_erase.mpr
        ⟨fun he => hn' (he ▸ hz),hs' hz⟩⟩
    · rintro rfl
      exact ⟨mem_restrict.mpr ⟨ht,hs.trans he⟩,fun hh => notMem_erase _ _ (hs hh)⟩
  have two : ∀ t ∈ A, (W.filter (fun y => y ∉ t)).card = 2 := by
    intro t ht
    obtain ⟨hb,hs⟩ := mem_restrict.mp ht
    have he : W.filter (fun y => y ∉ t) = W \ t := by ext; simp
    rw [he,card_sdiff_of_subset hs,hn,h.sys.triple _ hb]
  have count : (∑ y ∈ W, (A.filter (fun t => y ∉ t)).card) =
      ∑ t ∈ A, (W.filter (fun y => y ∉ t)).card := by
    simp only [card_eq_sum_ones,sum_filter]
    rw [sum_comm]
  rw [sum_const_nat one,sum_const_nat two,hn] at count
  omega

end CubicModel
end A401266Lean
