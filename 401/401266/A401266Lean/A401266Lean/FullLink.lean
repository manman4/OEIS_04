import A401266Lean.SparseCover

/-! On sixteen full points all internal degrees are at least four. They cannot
all equal four. A block among the neighbors of a point of degree at least
five would give four blocks on at most seven points. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace System
variable (h : System V H) (hv : V.card = 23) {S : Points}
include h hv

theorem high_internal (hs : S ⊆ fullPoints V H) (hc : S.card = 16) :
    (∀ x ∈ S, 4 ≤ degree (restrict H S) x) ∧ ∃ x ∈ S, 5 ≤ degree (restrict H S) x := by
  have low (x : ℕ) (hx : x ∈ S) : 4 ≤ degree (restrict H S) x := by
    have hn : x ∉ V \ S := fun hm => (mem_sdiff.mp hm).2 hx
    have sz := h.row_size hn
    rw [card_sdiff_of_subset (full_sub hs),hv,hc] at sz
    have := h.full_row hv (full_sub hs) hx (hs hx)
    omega
  refine ⟨low,?_⟩
  by_contra! bad
  have eq (x : ℕ) (hx : x ∈ S) : degree (restrict H S) x = 4 := by have := low x hx; grind
  have hh := (h.restrictTo S).degree_sum
  rw [sum_const_nat eq,hc] at hh
  omega

omit hv in
theorem free_neighbors
    (small : ∀ T ⊆ S, T.card ≤ 7 → (restrict H T).card ≤ 3)
    (hx : x ∈ S) (hd : 3 ≤ degree (restrict H S) x) :
    Free H (neighbors (restrict H S) S x) := by
  let R := row (restrict H S) (S.erase x) x
  have g := h.restrictTo S
  have m : PairsOn (S.erase x) R := g.row_pairs (notMem_erase _ _)
  intro t ht sub
  have choose_pair (a : ℕ) (ha : a ∈ t) : ∃ p ∈ R, a ∈ p := mem_biUnion.mp (sub ha)
  choose! f hf hf' using choose_pair
  have sf : t.image f ⊆ R := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact hf a ha
  have ht3 := h.triple t ht
  obtain ⟨M,hm,hr,hc⟩ := exists_subsuperset_card_eq sf
    (card_image_le.trans ht3.le) (by unfold R; rwa [g.row_degree])
  have ma : PairsOn (S.erase x) M := ⟨fun _ hp => m.sub _ (hr hp),fun _ hp => m.size _ (hr hp),
    fun _ hp _ hq hn => m.sep (hr hp) (hr hq) hn⟩
  let A := insert x (M.biUnion id)
  have sa : A ⊆ S := insert_subset hx (ma.union_sub.trans (erase_subset _ _))
  have ca : A.card ≤ 7 := by
    refine (card_insert_le _ _).trans ?_
    rw [ma.union_card,hc]
  have nt : x ∉ t := fun hh => notMem_erase x S (m.union_sub (sub hh))
  have sub' : t ⊆ A := fun a ha => mem_insert_of_mem
    (mem_biUnion.mpr ⟨f a,hm (mem_image_of_mem _ ha),hf' a ha⟩)
  let B := M.image (insert x)
  have nb : t ∉ B := by
    intro hn
    obtain ⟨p,_,eq⟩ := mem_image.mp hn
    exact nt (eq ▸ mem_insert_self _ _)
  have inj : Set.InjOn (insert x) (M : Set Points) := by
    intro p hp q hq he
    have np : x ∉ p := fun h => notMem_erase x S (ma.sub _ hp h)
    have nq : x ∉ q := fun h => notMem_erase x S (ma.sub _ hq h)
    simpa [np,nq] using congrArg (fun a : Points => a.erase x) he
  have sb : B ⊆ restrict H A := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    exact mem_restrict.mpr ⟨(mem_restrict.mp (mem_row.mp (hr hp)).2.2).1,
      insert_subset_insert x (fun y hy => mem_biUnion.mpr ⟨p,hp,hy⟩)⟩
  have bound := (card_le_card (insert_subset (mem_restrict.mpr ⟨ht,sub'⟩) sb)).trans (small A sa ca)
  rw [card_insert_of_notMem nb,show B.card = _ from card_image_of_injOn inj,hc] at bound
  omega

theorem not82 (ha : alpha V H ≤ 8) (hb : Min17 V H) (hc : H.card = 82) : False := by
  have := h.full_count hv
  obtain ⟨S,hs,he⟩ := exists_subset_card_eq (show 16 ≤ (fullPoints V H).card by omega)
  obtain ⟨x,hx,hd⟩ := (h.high_internal hv hs he).2
  have hf := h.free_neighbors (S := S) (by
    intro T ht h7
    have := h.small_full_set hv hb hc.le (ht.trans hs) h7
    omega) hx (by omega)
  have g := h.restrictTo S
  have su := (g.row_pairs (notMem_erase x S)).union_sub
  have hu := (le_alpha (su.trans ((erase_subset _ _).trans (full_sub hs))) hf).trans ha
  change (neighbors (restrict H S) S x).card ≤ 8 at hu
  rw [g.neighbor_card] at hu
  omega

end System

end A401266Lean
