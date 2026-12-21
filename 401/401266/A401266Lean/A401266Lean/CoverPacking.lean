import A401266Lean.RestoreBounds

/-! Covering rows indexed by the outside points. Rows may share endpoints,
but not a whole edge. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

open RowSearch

def Pack (V : Points) (H : Family) (k t : ℕ) : Prop :=
  Packed (Feasible (unused H V) (targets V H k)) t

variable {k t : ℕ} {S : Points} {M : Family}

theorem System.link_feasible (h : System V H) (ha : alpha V H ≤ k) (hs : S ⊆ V)
    (hx : x ∈ V \ S) :
    Feasible (unused (restrict H S) S) (targets S (restrict H S) k) (row H S x) := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  refine ⟨?_,h.row_matching hn,?_⟩
  · intro p hp
    obtain ⟨ht,hc,_⟩ := mem_row.mp hp
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ht,hc⟩,(h.row_unused hn hp).2⟩
  · intro u hu
    obtain ⟨ht,hf,hc⟩ := mem_targets.mp hu
    exact h.row_hits hs hx hn ht ((free_restrict ht).mp hf) (hc.symm ▸ ha)

theorem System.link_emitted (h : System V H) (ha : alpha V H ≤ k) (hx : x ∈ V)
    (b : Policy) :
    Emits b true (unused (restrict H (V.erase x)) (V.erase x))
      (targets (V.erase x) (restrict H (V.erase x)) k) (degree H x) (row H (V.erase x) x) :=
  (exact_iff b).mpr ⟨h.link_feasible ha (erase_subset _ _) (mem_sdiff.mpr ⟨hx,notMem_erase _ _⟩),
    h.row_degree x⟩

theorem enumerate_points (S : Points) (hc : S.card = t) :
    ∃ g : Fin t → ℕ, (∀ i, g i ∈ S) ∧ Function.Injective g := by
  induction t generalizing S with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ t ih =>
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨g,hg,hi⟩ := ih (S.erase z) (by rw [card_erase_of_mem hz,hc]; rfl)
    let f : Fin (t+1) → ℕ := Fin.cases z g
    refine ⟨f,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hz
      | succ i => exact (mem_erase.mp (hg i)).2
    · intro i j e
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · exact ((mem_erase.mp (hg _)).1 e.symm).elim
      · exact ((mem_erase.mp (hg _)).1 e).elim
      · exact congrArg Fin.succ (hi e)

theorem System.pack (h : System V H) (ha : alpha V H ≤ k) (hs : S ⊆ V)
    (hc : (V \ S).card = t) : Pack S (restrict H S) k t := by
  obtain ⟨g,hg,hi⟩ := enumerate_points _ hc
  exact ⟨fun i => row H S (g i),fun i => h.link_feasible ha hs (hg i),
    fun i j hne => h.rows_disjoint (mem_sdiff.mp (hg i)).2 (fun he => hne (hi he))⟩

theorem Pack.weaken {s : ℕ} (hp : Pack V H k t) (le : s ≤ t) : Pack V H k s := by
  obtain ⟨r,hr,hd⟩ := hp
  exact ⟨fun i => r (Fin.castLE le i),fun i => hr _,fun i j hij =>
    hd _ _ (fun he => hij (Fin.ext (congrArg (fun a : Fin t => a.val) he)))⟩

theorem row_capacity (hf : Feasible (unused H V) (targets V H k) M) :
    M.card ≤ V.card / 2 := by
  have info (p : Points) (hp : p ∈ M) := mem_powersetCard.mp (mem_filter.mp (hf.1 hp)).1
  have h : PairsOn V M := ⟨fun _ hp => (info _ hp).1,fun _ hp => (info _ hp).2,hf.2.1⟩
  have hc := card_le_card h.union_sub
  rw [h.union_card] at hc
  omega

theorem pack_search_iff (b : Policy) :
    Pack V H k t ↔ Packed (Emits b false (unused H V) (targets V H k) (V.card / 2)) t := by
  rw [← packed_iff]
  constructor
  · rintro ⟨r,hr,hd⟩
    exact ⟨r,fun i => ⟨hr i,row_capacity (hr i)⟩,hd⟩
  · rintro ⟨r,hr,hd⟩
    exact ⟨r,fun i => (hr i).1,hd⟩

end A401266Lean
