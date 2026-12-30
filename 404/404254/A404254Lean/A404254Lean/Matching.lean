import A404254Lean.Common

/-! Common-vertex case. A matching spends at most half its vertices
on an independent set. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G T : Graph} {s D I : Vertices} {x v : ℕ}

theorem cross_sum (T : Graph) (s D : Vertices) :
    (∑ x ∈ s, (T.nbr D x).card) = ∑ y ∈ D, (T.nbr s y).card := by
  simp only [nbr,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [show T.adj x y ↔ T.adj y x from flip]

theorem sum_bound (f : ℕ → ℕ) (k : ℕ) (h : ∀ i ∈ s, f i ≤ k) :
    (∑ i ∈ s, f i) ≤ s.card * k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have b := ih (fun i hi => h i (mem_insert_of_mem hi))
    have c := h x (mem_insert_self ..)
    rw [sum_insert hx,card_insert_of_notMem hx,Nat.add_mul,one_mul]
    omega

theorem matching_half (d : ∀ i ∈ D, (T.nbr D i).card = 1)
    (sub : I ⊆ D) (h : T.indep I) : 2 * I.card ≤ D.card := by
  have eq (i) (hi : i ∈ I) : T.nbr (D \ I) i = T.nbr D i := by
    ext x
    simp only [nbr,mem_filter,mem_sdiff]
    exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,fun a => h hi a e.2⟩,e.2⟩⟩
  have b : (∑ x ∈ D \ I, (T.nbr I x).card) ≤ (D \ I).card * 1 := by
    apply sum_bound
    intro x hx
    exact (card_le_card (filter_subset_filter _ sub)).trans_eq (d x (mem_sdiff.mp hx).1)
  rw [← cross_sum,sum_congr (s₂:=I) (g:=fun _ => 1) rfl
    (fun i hi => by rw [eq i hi,d i (sub hi)])] at b
  simp [card_sdiff_of_subset sub] at b
  have := card_le_card sub
  omega

theorem link_sub (T : Graph) (s : Vertices) (v : ℕ) : T.nbr s v ⊆ s.erase v :=
  fun _ m => mem_erase.mpr ⟨(ne (mem_filter.mp m).2).symm,(mem_filter.mp m).1⟩

theorem common_matching (hf : G.free s 5) (h : G.hits s 6)
    (n : s.card = 14) (hv : v ∈ s) (t : ¬G.compl.tri (s.erase v))
    (hx : x ∈ G.compl.nbr s v) : (G.compl.nbr (G.compl.nbr s v) x).card = 1 := by
  have ub : (G.compl.nbr (G.compl.nbr s v) x).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨a,b⟩ := mem_filter.mp hy
    obtain ⟨c,d⟩ := mem_filter.mp hz
    exact no_path_in_link hf h n hv t a hx c (G.compl.symm b) d
  have xv := G.compl.link_sub s v hx
  have r := common_vertex_regular hf n hv t x xv
  have pos : 0 < (G.compl.nbr (G.compl.nbr s v) x).card := by
    by_contra! e
    have j : G.compl.indep (insert v (G.compl.nbr (s.erase v) x)) := by
      apply indep_insert (indep_nbr t xv)
      intro y hy vy
      obtain ⟨p,q⟩ := mem_filter.mp hy
      have b : y ∈ G.compl.nbr (G.compl.nbr s v) x :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_erase.mp p).2,vy⟩,q⟩
      exact (card_pos.mpr ⟨y,b⟩).not_ge e
    have a := compl_alpha hf _
      (insert_subset hv (Subset.trans (nbr_subset ..) (erase_subset ..))) j
    have out : v ∉ G.compl.nbr (s.erase v) x :=
      fun m => notMem_erase _ _ (mem_filter.mp m).1
    rw [card_insert_of_notMem out,r] at a
    contradiction
  omega

theorem missed_pair (a : T.alphaLE s 4) (n : s.card = 14) (hv : v ∈ s)
    (t : ¬T.tri (s.erase v)) (hx : x ∈ (s.erase v) \ T.nbr s v) :
    ∃ i ∈ T.nbr s v, ∃ j ∈ T.nbr s v, T.adj i j ∧ ¬T.adj x i ∧ ¬T.adj x j := by
  obtain ⟨xe,no⟩ := mem_sdiff.mp hx
  have xs := (mem_erase.mp xe).2
  have xv : ¬T.adj x v := fun e => no (mem_filter.mpr ⟨xs,T.symm e⟩)
  have eq : T.nbr s x = T.nbr (s.erase v) x := by
    ext i
    simp only [nbr,mem_filter,mem_erase]
    exact ⟨fun e => ⟨⟨fun l => xv (l ▸ e.2),e.1⟩,e.2⟩,fun e => ⟨e.1.2,e.2⟩⟩
  have r := thirteen_regular t (alpha_sub (erase_subset ..) a) (by rw [card_erase_of_mem hv,n]) xe
  have d := T.card_nbr_add_miss xs
  rw [eq,r] at d
  have tri : T.tri (T.miss s x) := by
    by_contra q
    have := tri_free_bound_three q (miss_alpha a xs)
    omega
  let W := (T.miss s x).erase v
  have sb : W ⊆ s.erase v := erase_subset_erase v (miss_subset ..)
  have m : v ∈ T.miss s x := mem_filter.mpr ⟨hv,(mem_erase.mp xe).1.symm,xv⟩
  by_contra! e
  have j : T.indep (T.nbr W v) := by
    intro i hi k hk ik
    obtain ⟨iw,vi⟩ := mem_filter.mp hi
    obtain ⟨kw,vk⟩ := mem_filter.mp hk
    have x₁ := mem_filter.mp (mem_erase.mp iw).2
    have x₂ := mem_filter.mp (mem_erase.mp kw).2
    exact x₂.2.2 (e i (mem_filter.mpr ⟨x₁.1,vi⟩) k (mem_filter.mpr ⟨x₂.1,vk⟩) ik x₁.2.2)
  have z := no_extra_triangle (v:=v) (u:=W) (fun q => t (tri_mono sb q)) (notMem_erase _ _) j
  exact z (by simpa [W,insert_erase m] using tri)

end A404254Lean.Graph
