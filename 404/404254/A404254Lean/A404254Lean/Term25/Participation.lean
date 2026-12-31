import A404254Lean.Term25.Triples

/-! Participation in an independent triple, with a fixed independent block. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s I H : Vertices} {v x y z : ℕ}

theorem partners (f : G.free H 4) (h : G.hits H 8) (n : H.card = 12)
    (j : x ∈ H) (key : ℕ → ℕ) :
    ∃ y ∈ H, ∃ z ∈ H, key z ≤ key y ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.indep {x,y,z} := by
  obtain ⟨U,u,c,i,m⟩ := member_three f h n j
  have k : (U.erase x).card = 2 := by rw [card_erase_of_mem m,c]
  obtain ⟨y,z,d,e⟩ := card_eq_two.mp k
  have l : y ∈ U.erase x := by simp [e]
  have r : z ∈ U.erase x := by simp [e]
  obtain ⟨p,b⟩ := mem_erase.mp l
  obtain ⟨q,a⟩ := mem_erase.mp r
  rcases le_total (key z) (key y) with w|w
  · exact ⟨y,u b,z,u a,w,p.symm,q.symm,d,indep_sub (by simp [insert_subset_iff,m,b,a]) i⟩
  exact ⟨z,u a,y,u b,w,q.symm,p.symm,d.symm,indep_sub (by simp [insert_subset_iff,m,b,a]) i⟩

theorem fixed_partner (f : G.free H 4) (h : G.hits H 8) (n : H.card = 12)
    (u : I ⊆ H) (i : G.indep I) (j : x ∈ I) (key : ℕ → ℕ) :
    (I.card = 3 ∧ G.indep I) ∨
    (∃ y ∈ H \ I, G.nbr I y = ∅) ∨
    (∃ y ∈ H \ I, ∃ z ∈ H \ I, key z ≤ key y ∧ y ≠ z ∧
      ¬G.adj y x ∧ ¬G.adj z x ∧ ¬G.adj y z) ∨ I.card ≠ 2 ∧ I.card ≠ 3 := by
  by_cases k : I.card = 3
  · exact .inl ⟨k,i⟩
  by_cases l : I.card = 2
  case neg => exact .inr (.inr (.inr ⟨l,k⟩))
  obtain ⟨y,a,z,b,w,p,q,d,t⟩ := partners f h n (u j) key
  have step (r s : ℕ) (e : x ≠ r) (o : r ∈ I) (m : s ∈ H)
      (ne : x ≠ s) (g : r ≠ s) (st : G.indep {x,r,s}) :
      ∃ y ∈ H \ I, G.nbr I y = ∅ := by
    have eq : ({x,r} : Vertices) = I :=
      eq_of_subset_of_card_le (by simp [insert_subset_iff,j,o]) (by simp [l,e])
    rw [← eq]
    refine ⟨s,mem_sdiff.mpr ⟨m,by simp [Ne.symm ne,Ne.symm g]⟩,?_⟩
    exact eq_empty_iff_forall_notMem.mpr fun _ a' =>
      st (by simp : s ∈ ({x,r,s} : Vertices))
        ((show ({x,r} : Vertices) ⊆ {x,r,s} by simp [insert_subset_iff]) (mem_filter.mp a').1)
        (mem_filter.mp a').2
  by_cases e : y ∈ I
  · exact .inr (.inl (step y z p e b q d t))
  by_cases g : z ∈ I
  · exact .inr (.inl (step z y q g a p d.symm (by rwa [show ({x,z,y} : Vertices) = {x,y,z} by ext; simp; tauto])))
  exact .inr (.inr (.inl ⟨y,mem_sdiff.mpr ⟨a,e⟩,z,mem_sdiff.mpr ⟨b,g⟩,w,d,
    t (by simp) (by simp),t (by simp) (by simp),t (by simp) (by simp)⟩))


def Participates (G : Graph) (M I R : Vertices) (r t : ℕ → Vertices) (key : ℕ → ℕ) (x : ℕ) :=
  2 ≤ (I \ t x).card ∨
  (∃ y ∈ R, x ≠ y ∧ CanSeparate G M I r t x y ∧ (I \ (t x ∪ t y)).Nonempty) ∨
  (∃ y ∈ R, ∃ z ∈ R, key z ≤ key y ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ CanSeparate G M I r t x y ∧
    CanSeparate G M I r t x z ∧ CanSeparate G M I r t y z ∧ RowSet G M {x,y,z} r)

theorem participates (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (no : G.alphaLE (G.nbr s v) 3) (n : (G.nbr s v).card = 12)
    (u : I ⊆ G.nbr s v) (i : G.indep I) (key : ℕ → ℕ) (j : x ∈ G.nbr s v \ I) :
    Participates G (G.miss s v) I (G.nbr s v \ I) (G.nbr (G.miss s v)) (G.nbr I) key x := by
  have l := (mem_sdiff.mp j).1
  obtain ⟨y,h,z,k,w,p,q,d,t⟩ := partners (nbr_free m b.free)
    (hits_sub (G.nbr_subset ..) b.hits) n l key
  have xy : ¬G.adj x y := t (by simp) (by simp)
  have xz : ¬G.adj x z := t (by simp) (by simp)
  have yz : ¬G.adj y z := t (by simp) (by simp)
  by_cases ey : y ∈ I
  · by_cases ez : z ∈ I
    · have f : ({y,z} : Vertices) ⊆ I \ G.nbr I x := by
        simp [insert_subset_iff,ey,ez,nbr,xy,xz]
      exact .inl (by simpa [d] using card_le_card f)
    have r := mem_sdiff.mpr ⟨k,ez⟩
    exact .inr (.inl ⟨z,r,q,real_separate b a m no u i j r q xz,y,by simp [ey,nbr,xy,
      show ¬G.adj z y from fun e => yz (G.symm e)]⟩)
  have e := mem_sdiff.mpr ⟨h,ey⟩
  by_cases ez : z ∈ I
  · exact .inr (.inl ⟨y,e,p,real_separate b a m no u i j e p xy,z,by simp [ez,nbr,xz,yz]⟩)
  have r := mem_sdiff.mpr ⟨k,ez⟩
  exact .inr (.inr ⟨y,e,z,r,w,p,q,d,real_separate b a m no u i j e p xy,real_separate b a m no u i j r q xz,
    real_separate b a m no u i e r d yz,
    real_set b a m (by simp [insert_subset_iff,l,h,k]) t⟩)

theorem pool_window {R : Vertices} {pool : Finset Vertices} {r : ℕ → Vertices}
    {lo hi : ℤ} (h : 0 < R.card) (inPool : ∀ i ∈ R, r i ∈ pool)
    (low : lo ≤ (used r R z : ℤ)) (high : (used r R z : ℤ) ≤ hi) :
    pool.Nonempty ∧
    lo ≤ (if ∃ X ∈ pool, z ∈ X then (R.card : ℤ) else 0) ∧
    (if ∀ X ∈ pool, z ∈ X then (R.card : ℤ) else 0) ≤ hi := by
  obtain ⟨j,k⟩ := card_pos.mp h
  refine ⟨⟨_,inPool _ k⟩,?_,?_⟩
  · split
    · have : used r R z ≤ R.card := card_filter_le ..
      omega
    next e =>
      have : used r R z = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
        (fun i m => e ⟨_,inPool i (mem_filter.mp m).1,(mem_filter.mp m).2⟩))
      omega
  split
  next e =>
    have : used r R z = R.card := congrArg Finset.card (filter_true_of_mem
      (show ∀ i ∈ R, z ∈ r i from fun i m => e _ (inPool i m)))
    omega
  omega

end A404254Lean.Term25
