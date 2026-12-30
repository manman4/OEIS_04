import A404254Lean.Poles

/-! Positions around the common six-cycle of each outside edge.
The value six marks a label outside the cycle. -/
namespace A404254Lean.Seventeen
open Finset Graph

def pos6 (a i : ℕ) : ℕ :=
  if a = 12 then
    if i = 0 then 0 else if i = 4 then 1 else if i = 3 then 2 else
    if i = 5 then 3 else if i = 9 then 4 else if i = 8 then 5 else 6
  else
    if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 2 else
    if i = 5 then 3 else if i = 6 then 4 else if i = 7 then 5 else 6

def cycleTest (a : ℕ) : Prop :=
  ∀ i j : Fin 12,
    (pos6 a i < 6 ↔ i.val ∉ holes a ∧ i.val ∉ holes (a+1)) ∧
    (pos6 a i < 6 → pos6 a j < 6 →
      (pos6 a i = pos6 a j → i = j) ∧
      (edge i j = true ↔ pos6 a i + 1 = pos6 a j ∨ pos6 a j + 1 = pos6 a i ∨
        pos6 a i + 5 = pos6 a j ∨ pos6 a j + 5 = pos6 a i))

set_option maxHeartbeats 2000000 in
theorem common_cycles {a : ℕ} (h : a = 12 ∨ a = 14) : cycleTest a := by
  rcases h with rfl|rfl <;> unfold cycleTest <;> decide +kernel

open scoped Classical
variable {a i j : ℕ} {u : Vertices}

theorem positions (h : a = 12 ∨ a = 14) (sub : u ⊆ base)
    (p : ∀ x ∈ u, H.adj a x) (q : ∀ x ∈ u, H.adj (a+1) x)
    (hi : i ∈ u) : pos6 a i < 6 := by
  have ha : a ∈ extra := by rw [extra_eq]; rcases h with rfl|rfl <;> simp
  have hb : a+1 ∈ extra := by rw [extra_eq]; rcases h with rfl|rfl <;> decide
  let x : Fin 12 := ⟨i,mem_range.mp (sub hi)⟩
  exact (common_cycles h x x).1.mpr
    ⟨(between ha (sub hi)).mp (p i hi),(between hb (sub hi)).mp (q i hi)⟩

theorem common_no_tri (h : a = 12 ∨ a = 14) (sub : u ⊆ base)
    (p : ∀ x ∈ u, H.adj a x) (q : ∀ x ∈ u, H.adj (a+1) x) : ¬H.tri u := by
  have diff {x y} (hx : x ∈ u) (hy : y ∈ u) (e : H.adj x y) :
      pos6 a x % 2 ≠ pos6 a y % 2 := by
    have b := ((common_cycles h ⟨x,mem_range.mp (sub hx)⟩ ⟨y,mem_range.mp (sub hy)⟩).2
      (positions h sub p q hx) (positions h sub p q hy)).2.mp e
    dsimp only at b
    omega
  rintro ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩
  have := diff hx hy xy
  have := diff hx hz xz
  have := diff hy hz yz
  omega

theorem extra_free : H.free extra 3 := by
  apply free_three_iff.mpr
  rintro ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩
  have := (outside_edge hx hy).mp xy
  have := (outside_edge hx hz).mp xz
  have := ne yz
  omega

theorem oriented_pair (sub : u ⊆ extra) (e : ∃ x ∈ u, ∃ y ∈ u, H.adj x y) :
    ∃ a, (a = 12 ∨ a = 14) ∧ a ∈ u ∧ a+1 ∈ u := by
  obtain ⟨x,hx,y,hy,xy⟩ := e
  rcases (outside_edge (sub hx) (sub hy)).mp xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨12,.inl rfl,hx,hy⟩
  · exact ⟨12,.inl rfl,hy,hx⟩
  · exact ⟨14,.inr rfl,hx,hy⟩
  · exact ⟨14,.inr rfl,hy,hx⟩

theorem split_top (sub : u ⊆ top) :
    u \ base ⊆ extra ∧ (u ∩ base).card + (u \ base).card = u.card :=
  ⟨fun _ hx => mem_sdiff.mpr ⟨sub (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩,
    by rw [Nat.add_comm,card_sdiff_add_card_inter]⟩

theorem build17_free : H.free top 5 := by
  intro u sub c
  obtain ⟨out,b⟩ := split_top sub
  have k := clique_sub (show u ∩ base ⊆ u from inter_subset_left) c
  have j := clique_sub (show u \ base ⊆ u from sdiff_subset) c
  have r := poles_free _ inter_subset_right k
  have l := extra_free _ out j
  by_contra! z
  obtain ⟨x,y,xy,e⟩ := card_eq_two.mp (show (u \ base).card = 2 by omega)
  have hx : x ∈ u \ base := by simp [e]
  have hy : y ∈ u \ base := by simp [e]
  obtain ⟨a,ha,hu,hv⟩ := oriented_pair out ⟨x,hx,y,hy,j hx hy xy⟩
  have f (v) (h : v ∈ u \ base) (w) (hw : w ∈ u ∩ base) : H.adj v w := by
    obtain ⟨vu,vo⟩ := mem_sdiff.mp h
    obtain ⟨wu,wi⟩ := mem_inter.mp hw
    exact c vu wu (fun m => vo (m.symm ▸ wi))
  exact common_no_tri ha inter_subset_right (f a hu) (f (a+1) hv) (clique_tri k (by omega))

end A404254Lean.Seventeen
