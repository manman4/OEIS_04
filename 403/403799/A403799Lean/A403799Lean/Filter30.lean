import A403799Lean.ExactCover
import A403799Lean.FivePoints

/-! Ordinary rows and the B=30 fast filter. -/
namespace A403799
open Finset

def ordinary (f : Paint) (m : Mark) (i : Fin 13) :=
  unmarked f m i = 0 ∧ excess f m i = 0

theorem ordinary_profile {f : Paint} {m : Mark} (hf : Valid f) (hm : Marked f m)
    (ht : (full f).card = 3) {i} (hi : i ∈ rest f) (h : ordinary f m i) :
    numCenters f i = spare f i ∧ marks m i + spare f i = 3 ∧
    (∀ v, deg f v i = 0 ↔ m v = i) ∧
    ∀ v, baseCount f v i = if m v = i then 2 else 0 := by
  obtain ⟨u,x⟩ := h
  have b := row_budget f m hf hm i
  have d := max_defect f m hf hm i hi
  have r := mark_le f m hm i
  simp only [u,x] at b
  unfold unmarked at u
  unfold excess at x
  refine ⟨by omega,by omega,?_,?_⟩
  · have sub : (univ.filter fun v => m v = i) ⊆ univ.filter (fun v => deg f v i = 0) := by
      intro v hv
      obtain ⟨h1,h2⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨h1,h2 ▸ (hm v).2⟩
    have eq := eq_of_subset_of_card_le sub (show missing f i ≤ marks m i by omega)
    intro v
    simpa using (show v ∈ univ.filter (fun v => deg f v i = 0) ↔
      v ∈ univ.filter (fun v => m v = i) by rw [eq])
  · have h : ∀ v, (if m v = i then 2 else 0) ≤ baseCount f v i := by
      intro v
      split_ifs with hv
      · rw [← hv]; exact (hm v).1
      · omega
    intro v
    by_contra ne
    have lt := sum_lt_sum (s := univ) (fun v _ => h v)
      ⟨v,mem_univ _,lt_of_le_of_ne (h v) (Ne.symm ne)⟩
    rw [← sum_filter] at lt
    have ll : 2*marks m i < ∑ v, baseCount f v i := by simpa [marks,mul_comm] using lt
    omega

theorem filter30 {f : Paint} {m : Mark} (hf : Valid f) (hm : Marked f m)
    (hb : (allCherries f).card = 30) : ∀ i, ordinary f m i := by
  intro i
  obtain ⟨u,x,_⟩ := totals f m hf hm
  have a := single_le_sum (s := univ) (f := unmarked f m) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have b := single_le_sum (s := univ) (f := excess f m) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact ⟨by omega,by omega⟩

/-- A five-set specifies its triangle resources uniquely: either two
bases or one extra triangle and its complementary outside pair. -/
inductive Block {n k : ℕ} (f : Coloring n k) (s : Finset (Fin n)) : Finset (PairSet n) → Prop
  | bow {p q} (a : p ∈ inside f s) (b : q ∈ inside f s) (ne : p ≠ q) : Block f s {p,q}
  | mixed {p} (a : p ∈ inside f s) (out : s \ support p ∈ outside f) : Block f s {p}

lemma block_unique {n k} {f : Coloring n k} (hn : 4 ≤ n) (hf : Valid f) {s : Finset (Fin n)} (h : s.card = 5)
    {P} (a : Block f s P) : P = inside f s := by
  cases a with
  | @bow p q x y ne => exact (five_points (p := p) (q := q) hn hf h x y ne).2.2.symm
  | @mixed p x y => exact (no_outside_pair (c := f) (s := s) (p := p) hn hf h x y).symm

/-- Bit parallelism: intersections and unions are exact at each lane. -/
theorem lane {α : Type} (A B C : α → Bool) (x : α) :
    ((A x && B x) || C x) = true ↔ (A x = true ∧ B x = true) ∨ C x = true := by
  simp
end A403799
