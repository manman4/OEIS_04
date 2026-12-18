import A403799Lean.ColorClasses

/-! Triangles supporting adjacent equal edges form a linear packing. -/
namespace A403799
open Finset
variable {n k : ℕ} {c : Coloring n k}
abbrev PairSet (n : ℕ) := Finset (Finset (Fin n))
def support (p : PairSet n) := p.biUnion id

theorem support_pair (e f : Finset (Fin n)) : support {e,f} = e ∪ f := by
  ext x
  simp [support]

theorem Repeat.restrict {s : Finset (Fin n)} {p} (hp : Repeat c s p) :
    Repeat c (support p) p := by
  obtain ⟨e,he,f,hf,hne,eq,rfl⟩ := hp
  rw [support_pair]
  exact ⟨e, mem_powersetCard.mpr ⟨subset_union_left, (mem_powersetCard.mp he).2⟩,
    f, mem_powersetCard.mpr ⟨subset_union_right, (mem_powersetCard.mp hf).2⟩,hne,eq,rfl⟩

def Cherry (c : Coloring n k) (p : PairSet n) : Prop :=
  Repeat c univ p ∧ (support p).card = 3

theorem triangles_linear (hn : 4 ≤ n) (hc : Valid c) {p q}
    (hp : Cherry c p) (hq : Cherry c q) (hne : p ≠ q) :
    (support p ∩ support q).card ≤ 1 := by
  by_contra! h
  have he := card_union_add_card_inter (support p) (support q)
  rw [hp.2,hq.2] at he
  exact hne (unique_on_small hn hc (s := support p ∪ support q) (by omega)
    (hp.1.restrict.mono subset_union_left) (hq.1.restrict.mono subset_union_right))

/-- A third edge meeting the support of a cherry cannot repeat any
edge of the triangle, except for the original pair itself. -/
theorem incident_repeat (hn : 4 ≤ n) (hc : Valid c) {p} (hp : Cherry c p)
    {a b : Finset (Fin n)} (ha : a ∈ edges (support p)) (hb : b.card = 2)
    (hit : (support p ∩ b).Nonempty) (hne : a ≠ b) (eq : c a = c b) :
    p = {a,b} := by
  have h := card_union_add_card_inter (support p) b
  rw [hp.2,hb] at h
  have := card_pos.mpr hit
  exact unique_on_small hn hc (s := support p ∪ b) (by omega)
    (hp.1.restrict.mono subset_union_left)
    ⟨a,powersetCard_mono subset_union_left ha,b,
      mem_powersetCard.mpr ⟨subset_union_right,hb⟩,hne,eq,rfl⟩

theorem base_isolated (hn : 4 ≤ n) (hc : Valid c) {p} (hp : Cherry c p)
    {a b : Finset (Fin n)} (ha : a ∈ edges (support p)) (base : a ∉ p)
    (hb : b.card = 2) (hit : (support p ∩ b).Nonempty) (hne : a ≠ b) :
    c a ≠ c b := by
  intro eq
  exact base (by rw [incident_repeat hn hc hp ha hb hit hne eq]; simp)

end A403799
