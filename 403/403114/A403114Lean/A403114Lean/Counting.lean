import A403114Lean.Definitions

namespace A403114

/-- Double-count the nonempty intersections of blocks and colour classes. -/
theorem incidence_bounds {B C : Type*} [Fintype B] [Fintype C]
    (R : B → C → Prop) [DecidableRel R] {r q : ℕ}
    (hlow : ∀ b, r ≤ (Finset.univ.filter (R b)).card)
    (hupp : ∀ c, (Finset.univ.filter (fun b => R b c)).card ≤ q) :
    Fintype.card B * r ≤ Fintype.card C * q := by
  classical
  have hswap : (∑ b : B, (Finset.univ.filter (R b)).card) =
      ∑ c : C, (Finset.univ.filter (fun b => R b c)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  calc
    Fintype.card B * r = ∑ _ : B, r := by simp
    _ ≤ ∑ b : B, (Finset.univ.filter (R b)).card :=
      Finset.sum_le_sum (fun b _ => hlow b)
    _ = ∑ c : C, (Finset.univ.filter (fun b => R b c)).card := hswap
    _ ≤ ∑ _ : C, q := Finset.sum_le_sum (fun c _ => hupp c)
    _ = Fintype.card C * q := by simp

/-- A maximum size for homogeneous parts gives a lower bound for every colouring. -/
theorem order_le_colors_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k h : ℕ}
    (hmax : ∀ s : Finset V, Homogeneous G (s : Set V) → s.card ≤ h)
    (hc : Colorable G k) : Fintype.card V ≤ k*h := by
  classical
  obtain ⟨c,hc⟩ := hc
  have hlo (v : V) : 1 ≤ (Finset.univ.filter (fun i : Fin k => c v=i)).card := by
    exact Finset.card_pos.mpr ⟨c v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hup (i : Fin k) : (Finset.univ.filter (fun v : V => c v=i)).card ≤ h := by
    apply hmax
    apply homogeneous_mono (hc i)
    intro v hv
    exact (Finset.mem_filter.mp hv).2
  simpa using incidence_bounds (fun v i => c v=i) hlo hup

theorem order_le_cochromaticNumber_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) {h : ℕ}
    (hmax : ∀ s : Finset V, Homogeneous G (s : Set V) → s.card ≤ h) :
    Fintype.card V ≤ cochromaticNumber G*h :=
  order_le_colors_mul G hmax (colorable_cochromaticNumber G)

end A403114
