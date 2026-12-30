import A404254Lean.Icosahedron
import A404254Lean.Volumes

namespace A404254Lean.Graph
open Finset
open scoped Classical
theorem vol_insert {x : ℕ} {s : Vertices} (G : Graph) (h : x ∉ s) :
    G.vol (insert x s) = G.vol s + 2*(G.nbr s x).card := by
  have z : G.nbr (insert x s) x = G.nbr s x := by
    ext; simp only [nbr,mem_filter,mem_insert]; grind [Graph.loop]
  have f (i : ℕ) : (G.nbr (insert x s) i).card =
      (G.nbr s i).card + (if G.adj x i then 1 else 0) := by
    have ex : x ∉ G.nbr s i := fun e => h (mem_filter.mp e).1
    rw [show G.adj x i ↔ G.adj i x from flip]
    unfold nbr at *
    by_cases e : G.adj i x <;> simp [filter_insert,e,ex]
  unfold vol
  rw [sum_insert h,z,sum_congr rfl (fun i _ => f i),sum_add_distrib,← sum_filter]
  have eq : (∑ _i ∈ s.filter (G.adj x), (1:ℕ)) = (G.nbr s x).card := by simp [nbr]
  rw [eq]
  omega
end A404254Lean.Graph

namespace A404254Lean.Seventeen
open Finset Graph
open scoped Classical
variable {v : ℕ} {u : Vertices}

theorem ring_ind (hv : v ∈ base) : I.alphaLE (I.nbr base v) 2 :=
  pentagon_alpha (regular_ico v hv) (fun _ hy => regular_ring hv hy)

theorem ring_free (hv : v ∈ base) : ¬I.tri (I.nbr base v) :=
  pentagon_free (regular_ico v hv) (fun _ hy => regular_ring hv hy)

theorem wheel_ind (hv : v ∈ base) : I.alphaLE (I.miss base v) 2 := by
  rw [wheel hv]
  intro s sub i
  by_cases h : opposite v ∈ s
  · have z : s ⊆ {opposite v} := by
      intro x hx
      rcases mem_insert.mp (sub hx) with e|e
      · exact mem_singleton.mpr e
      · exact absurd (mem_filter.mp e).2 (i h hx)
    exact (card_le_card z).trans (by simp)
  exact ring_ind (anti_mem hv) _ (fun _ hx => (mem_insert.mp (sub hx)).resolve_left
    (fun e => h (e ▸ hx))) i

theorem ico_ind : I.alphaLE base 3 := by
  intro s sub i
  by_cases h : s.Nonempty
  · obtain ⟨x,hx⟩ := h
    have z : s.erase x ⊆ I.miss base x := by
      intro y hy
      obtain ⟨yx,ys⟩ := mem_erase.mp hy
      exact mem_filter.mpr ⟨sub ys,yx,i hx ys⟩
    have l := wheel_ind (sub hx) _ z (indep_sub (erase_subset ..) i)
    have := card_erase_add_one hx
    omega
  simp [not_nonempty_iff_eq_empty.mp h]

theorem thin_seven (sub : u ⊆ base) (c : u.card = 7) (t : ¬I.tri u) :
    (∀ i ∈ u, (I.nbr u i).card ≤ 2) ∧ I.vol u ≤ 14 ∧
      I.vol u = I.vol (base \ u) + 10 ∧ I.vol (base \ u) ≤ 4 := by
  have d (i) (hi : i ∈ u) : (I.nbr u i).card ≤ 2 :=
    ring_ind (sub hi) _ (filter_subset_filter _ sub) (indep_nbr t hi)
  have ub := vol_upper d
  have eq := volume_balance sub regular_ico
  rw [card_sdiff_of_subset sub,c,show base.card = 12 from card_range _] at eq
  exact ⟨d,by omega,by omega,by omega⟩

theorem wheel_four (hv : v ∈ base) (sub : u ⊆ I.miss base v) (c : u.card = 4) :
    6 ≤ I.vol u := by
  rw [wheel hv] at sub
  by_cases h : opposite v ∈ u
  · have e : I.nbr (u.erase (opposite v)) (opposite v) = u.erase (opposite v) := by
      apply Subset.antisymm (nbr_subset ..)
      intro x hx
      obtain ⟨ne',a⟩ := mem_erase.mp hx
      exact mem_filter.mpr ⟨hx,(mem_filter.mp ((mem_insert.mp (sub a)).resolve_left ne')).2⟩
    have b := I.vol_insert (notMem_erase (opposite v) u)
    rw [insert_erase h,e,card_erase_of_mem h,c] at b
    omega
  have sb : u ⊆ I.nbr base (opposite v) :=
    fun _ m => (mem_insert.mp (sub m)).resolve_left (fun q => h (q ▸ m))
  have b := volume_balance sb (fun _ hi => regular_ring (anti_mem hv) hi)
  rw [card_sdiff_of_subset sb,regular_ico _ (anti_mem hv),c] at b
  omega

theorem ico_bound : I.b base ≤ 6 := by
  apply Nat.le_of_lt_succ
  apply hits_iff.mp
  intro u sub c
  by_contra t
  have b := (thin_seven sub c t).2.2.2
  let R := base \ u
  have r : R.card = 5 := by
    unfold R
    rw [card_sdiff_of_subset sub,show base.card = 12 from card_range _,c]
  obtain ⟨v,hv,isol⟩ := isolated_of_sparse (show I.vol R < R.card from lt_of_le_of_lt b (by omega))
  have incl : R.erase v ⊆ I.miss base v := by
    intro j hj
    obtain ⟨jv,jr⟩ := mem_erase.mp hj
    exact mem_filter.mpr ⟨(mem_sdiff.mp jr).1,jv,isol j jr⟩
  have z := wheel_four (mem_sdiff.mp hv).1 incl (by rw [card_erase_of_mem hv,r])
  have l := I.vol_insert (notMem_erase v R)
  rw [insert_erase hv] at l
  change I.vol R ≤ 4 at b
  omega

end A404254Lean.Seventeen
