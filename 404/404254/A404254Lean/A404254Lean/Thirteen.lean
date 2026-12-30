import A404254Lean.Circular

/-! Five gaps of at least two summing to thirteen cannot avoid five
both as a single gap and as a sum of two successive gaps. -/
namespace A404254Lean
open Finset Graph

theorem gap_obstruction {a b c d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (hd : 2 ≤ d) (he : 2 ≤ e) (sum : a+b+c+d+e=13) :
    a=5 ∨ b=5 ∨ c=5 ∨ d=5 ∨ e=5 ∨ a+b=5 ∨ b+c=5 ∨ c+d=5 ∨ d+e=5 ∨ e+a=5 := by
  omega

set_option maxHeartbeats 1200000 in
theorem thirteen_free : cycle13.compl.free (range 13) 5 := by
  apply compl_free (k:=4)
  intro s hs i
  by_contra! n
  obtain ⟨a,ha,b,hb,c,hc,d,hd,e,he,ab,bc,cd,de⟩ := sorted_five n
  have top := mem_range.mp (hs he)
  have sep {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) (lt : x < y) :
      2 ≤ y-x ∧ y-x ≠ 5 ∧ y-x ≠ 8 ∧ y-x ≠ 12 := by
    have h := i hx hy
    simp only [cycle13,not_or] at h
    omega
  have p := sep ha hb ab
  have q := sep hb hc bc
  have r := sep hc hd cd
  have u := sep hd he de
  have v := sep ha he (by omega)
  have w := (sep ha hc (by omega)).2.1
  have x := (sep hb hd (by omega)).2.1
  have y := (sep hc he (by omega)).2.1
  have z := (sep ha hd (by omega)).2.2.1
  have t := (sep hb he (by omega)).2.2.1
  have bad := gap_obstruction (a:=b-a) (b:=c-b) (c:=d-c) (d:=e-d) (e:=13+a-e)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rcases bad with h|h|h|h|h|h|h|h|h|h
  · exact p.2.1 h
  · exact q.2.1 h
  · exact r.2.1 h
  · exact u.2.1 h
  · exact v.2.2.1 (by omega)
  · exact w (by omega)
  · exact x (by omega)
  · exact y (by omega)
  · exact z (by omega)
  · exact t (by omega)

theorem thirteen_no_tri : ¬cycle13.tri (range 13) := by
  rintro ⟨i,hi,j,hj,k,hk,x,y,z⟩
  simp only [cycle13] at x y z
  simp only [mem_range] at hi hj hk
  omega

theorem thirteen_bound : cycle13.compl.b (range 13) ≤ 5 := by
  apply b_le_iff.mpr
  intro s hs t
  apply tri_free_bound_two (fun h => thirteen_no_tri (tri_mono hs h))
  intro u hu i
  exact le_of_not_gt fun h =>
    t (tri_mono hu (clique_tri (clique_compl_iff.mpr i) h))

theorem six_to_nine {n : ℕ} (l : 6 ≤ n) (r : n ≤ 9) : F n = 4 :=
  squeeze lower_six (F_upper (card_range 9) nine_free nine_bound) l r

theorem upper_thirteen : F 13 ≤ 5 :=
  F_upper (card_range 13) thirteen_free thirteen_bound

theorem first_nine :
    ((List.range 9).map fun i => F (i+1)) = [1,2,2,2,3,4,4,4,4] := by
  change [F 1,F 2,F 3,F 4,F 5,F 6,F 7,F 8,F 9] = _
  rw [first,two_to_four (n:=2) (by decide) (by decide),
      two_to_four (n:=3) (by decide) (by decide),two_to_four (n:=4) (by decide) (by decide),
      fifth,six_to_nine (n:=6) (by decide) (by decide),six_to_nine (n:=7) (by decide) (by decide),
      six_to_nine (n:=8) (by decide) (by decide),six_to_nine (n:=9) (by decide) (by decide)]

end A404254Lean
