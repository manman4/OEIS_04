import A401266Lean.LastShapes
import A401266Lean.SideRepresentatives

/-! Check the local caps and the independence number on the two ten-point models. The classification count itself remains an external input. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace LastShapes
open SevenRoutes
variable {D E S B W X Y : Points} {G M : Family} {w a b c d : ℕ} {e : ℕ → ℕ}

def caps (G : Family) : Prop :=
  (∀ s ∈ points.powersetCard 6, (restrict G s).card ≤ 3) ∧
  (∀ s ∈ points.powersetCard 7, 1 ≤ (restrict G s).card ∧ (restrict G s).card ≤ 5) ∧
  (∀ s ∈ points.powersetCard 8, (restrict G s).card ≤ 6)

set_option maxHeartbeats 3000000 in
theorem model_caps : caps star ∧ caps tri := by
  unfold caps
  decide +kernel

theorem caps.local_bound (m : caps G) : SideLayers.Local points G := by
  constructor
  · intro s sub sz
    rw [show points.card = 10 by decide,if_pos rfl]
    rcases sz with h|h
    · have := (m.2.1 s (mem_powersetCard.mpr ⟨sub,h⟩)).2
      omega
    · have := m.2.2 s (mem_powersetCard.mpr ⟨sub,h⟩)
      omega
  · exact fun _ s sub h => m.1 _ (mem_powersetCard.mpr ⟨sub,h⟩)

theorem caps.independence (m : caps G) (sys : System points G)
    (six : ∃ s ∈ points.powersetCard 6, restrict G s = ∅) : alpha points G = 6 := by
  obtain ⟨s,hs,eq⟩ := six
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hs
  have low : 6 ≤ alpha points G := (le_alpha_iff sys).mpr
    ⟨s,sub,fun t ht st => notMem_empty t (eq ▸ mem_restrict.mpr ⟨ht,st⟩),size⟩
  by_contra ne
  obtain ⟨u,su,f,cu⟩ := (le_alpha_iff sys).mp (show 7 ≤ alpha points G by omega)
  obtain ⟨t,ht⟩ := card_pos.mp (m.2.1 u (mem_powersetCard.mpr ⟨su,cu⟩)).1
  exact f t (mem_restrict.mp ht).1 (mem_restrict.mp ht).2

end LastShapes

end A401266Lean
