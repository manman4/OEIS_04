import A404254Lean.Matching

/-! Internal degree sums on the two sides of a cut in a regular graph. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s u w : Vertices} {k : ℕ}

noncomputable def vol (G : Graph) (s : Vertices) :=
  ∑ x ∈ s, (G.nbr s x).card

theorem deg_split (sub : u ⊆ s) (G : Graph) (x : ℕ) :
    (G.nbr u x).card + (G.nbr (s \ u) x).card = (G.nbr s x).card := by
  have b : G.nbr u x ⊆ G.nbr s x := filter_subset_filter _ sub
  have e : G.nbr (s \ u) x = G.nbr s x \ G.nbr u x := by
    ext y; simp only [nbr,mem_filter,mem_sdiff]; tauto
  rw [e,card_sdiff_of_subset b,Nat.add_sub_of_le (card_le_card b)]

theorem vol_split (sub : u ⊆ s) (reg : ∀ i ∈ s, (G.nbr s i).card = k) :
    G.vol u + (∑ i ∈ u, (G.nbr (s \ u) i).card) = u.card*k := by
  unfold vol
  rw [← sum_add_distrib,sum_congr (s₂:=u) (g:=fun _ => k) rfl
    (fun i hi => by rw [deg_split sub,reg i (sub hi)]),sum_const]
  rfl

theorem volume_balance (sub : u ⊆ s) (reg : ∀ i ∈ s, (G.nbr s i).card = k) :
    G.vol u + (s \ u).card*k = G.vol (s \ u) + u.card*k := by
  have left := vol_split sub reg
  have right := vol_split (sdiff_subset (s:=s) (t:=u)) reg
  rw [sdiff_sdiff_eq_self sub,← cross_sum] at right
  omega

theorem vol_upper (b : ∀ i ∈ s, (G.nbr s i).card ≤ k) : G.vol s ≤ s.card*k :=
  sum_bound _ _ b

theorem vol_zero (i : G.indep s) : G.vol s = 0 := by
  apply sum_eq_zero
  intro x hx
  exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun _ hy =>
    i hx (mem_filter.mp hy).1 (mem_filter.mp hy).2)

theorem isolated_of_sparse (h : G.vol s < s.card) :
    ∃ i ∈ s, ∀ j ∈ s, ¬G.adj i j := by
  by_contra! e
  have ge (u : Vertices) (sub : u ⊆ s) : u.card ≤ ∑ i ∈ u, (G.nbr s i).card := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih =>
      obtain ⟨si,su⟩ := insert_subset_iff.mp sub
      obtain ⟨j,hj,ij⟩ := e i si
      have z : 0 < (G.nbr s i).card := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,ij⟩⟩
      have b := ih su
      rw [card_insert_of_notMem hi,sum_insert hi]
      omega
  exact h.not_ge (ge s (Subset.refl _))

theorem pentagon_alpha (n : s.card = 5)
    (reg : ∀ i ∈ s, (G.nbr s i).card = 2) : G.alphaLE s 2 := by
  intro u sub i
  have eq := volume_balance sub reg
  rw [vol_zero i,card_sdiff_of_subset sub] at eq
  omega

theorem pentagon_free (n : s.card = 5)
    (reg : ∀ i ∈ s, (G.nbr s i).card = 2) : ¬G.tri s := by
  have r : ∀ i ∈ s, (G.compl.nbr s i).card = 2 := by
    intro i hi
    have e : G.compl.nbr s i = G.miss s i := by ext; simp [compl,nbr,miss,ne_eq,eq_comm]
    have z := G.card_nbr_add_miss hi
    rw [e]
    have := reg i hi
    omega
  intro t
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := t
  have k : G.clique {a,b,c} := by
    intro i hi j hj ij
    simp only [mem_insert,mem_singleton] at hi hj
    have := G.symm ab
    have := G.symm ac
    have := G.symm bc
    grind
  have h := pentagon_alpha n r _ (show ({a,b,c} : Vertices) ⊆ s by
    simp [insert_subset_iff,ha,hb,hc]) (indep_compl_iff.mpr k)
  rw [triple_card (ne ab) (ne ac) (ne bc)] at h
  contradiction

end A404254Lean.Graph
