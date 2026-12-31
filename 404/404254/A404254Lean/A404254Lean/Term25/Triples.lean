import A404254Lean.Term25.Six

/-! The live mask filter is justified by membership in an actual independent
triple. Sorting keeps all three vertex positions even for repeated masks. -/
namespace A404254Lean.Term25
open Finset Graph
open scoped Classical
variable {G : Graph} {s I H M : Vertices} {v x y : ℕ}

theorem RowSet.sub {r : ℕ → Vertices} {J : Vertices} (w : RowSet G M I r) (u : J ⊆ I) :
    RowSet G M J r := by
  obtain ⟨h,f⟩ := w
  exact ⟨fun _ m => h _ (u m),fun _ m => f.meet _ (u m),
    fun _ p => f.cover _ (Subset.trans p u),fun _ p => f.pairs _ (Subset.trans p u),
    fun _ p => f.triple _ (Subset.trans p u),fun _ p => f.touch _ (Subset.trans p u)⟩

theorem ordered_triple {r : ℕ → Vertices} (w : RowSet G M I r) (k : I.card = 3)
    (key : ℕ → ℕ) :
    ∃ i j l, I = {i,j,l} ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ key i ≤ key j ∧ key j ≤ key l ∧
      RowSet G M {i,j} r ∧ RowSet G M {j,l} r ∧ RowSet G M {i,l} r ∧
      RowSet G M {i,j,l} r ∧ RowSet G M {l,j,i} r := by
  obtain ⟨xs,d,t,n,p,_⟩ := permute_rows I key
  rw [k] at n
  match xs with
  | [i,j,l] =>
    simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq] at t
    subst I
    simp at d p
    refine ⟨i,j,l,rfl,?_,?_,?_,?_,?_,w.sub ?_,w.sub ?_,w.sub ?_,w,w.sub ?_⟩ <;>
      first | tauto | simp [insert_subset_iff]
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at n

def Live (G : Graph) (H M : Vertices) (r : ℕ → Vertices) (x : ℕ) :=
  ∃ I ⊆ H, I.card = 3 ∧ x ∈ I ∧ RowSet G M I r

theorem live_row (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s) (n : (G.nbr s v).card = 12)
    (h : x ∈ G.nbr s v) :
    Live G (G.nbr s v) (G.miss s v) (G.nbr (G.miss s v)) x := by
  obtain ⟨I,p,k,i,j⟩ := member_three (nbr_free m b.free) (hits_sub (G.nbr_subset ..) b.hits) n h
  exact ⟨I,p,k,j,real_set b a m p i⟩

def Fits (G : Graph) (M : Vertices) (r : ℕ → Vertices) (x y : ℕ) :=
  ¬G.tri (r x ∩ r y) ∨ RowSet G M {x,y} r

theorem fits_row (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (h : x ∈ G.nbr s v) (k : y ∈ G.nbr s v) :
    Fits G (G.miss s v) (G.nbr (G.miss s v)) x y := by
  by_cases e : G.adj x y
  · exact .inl (b.pair_free (mem_filter.mp h).1 (mem_filter.mp k).1 (G.miss_subset ..) e)
  exact .inr (real_set b a m (insert_subset h (singleton_subset_iff.mpr k)) (indep_pair e))

theorem pack_links (row links : ℕ) (h : row < 4096) :
    (row + 4096 * links) % 4096 = row ∧ (row + 4096 * links) / 4096 = links := by
  omega

theorem recover_id {mask : ℕ → ℕ} (inj : Set.InjOn mask I) (h : x ∈ I) (k : y ∈ I)
    (l : mask x < 4096) (u : mask y < 4096) {p q : ℕ}
    (e : mask x + 4096 * p = mask y + 4096 * q) : x = y ∧ p = q := by
  exact ⟨inj h k (by omega),by omega⟩


theorem pack_bits (row links : ℕ) (h : row < 4096) :
    row ||| (links <<< 12) = row + 4096 * links := by
  rw [Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt (i:=12) (b:=row) h,Nat.shiftLeft_eq]
  change links * 4096 + row = _
  omega

theorem no_center_four (m : v ∈ s) (h : ∀ I, Four G s I → v ∈ I → False) :
    G.alphaLE (G.miss s v) 2 := by
  apply alpha_iff.mpr
  rintro ⟨I,u,n,i⟩
  have o : v ∉ I := miss_excludes u
  exact h (insert v I) ⟨insert_subset m (Subset.trans u (G.miss_subset ..)),
    by rw [card_insert_of_notMem o,n],miss_indep_extend u i⟩ (mem_insert_self ..)

theorem two_groups (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (n : (G.nbr s v).card = 12) (key : Vertices → ℕ) :
    let H := G.nbr s v
    let M := G.miss s v
    ∃ I ⊆ H, ∃ J ⊆ H, I.card = 3 ∧ J.card = 3 ∧ Disjoint I J ∧ key J ≤ key I ∧
      RowSet G M I (G.nbr M) ∧ RowSet G M J (G.nbr M) ∧
      ∀ i ∈ I, ∀ j ∈ J, Fits G M (G.nbr M) i j := by
  have f := nbr_free m b.free
  obtain ⟨I,u,k,i⟩ := ramsey_nine f (by omega)
  obtain ⟨J,p,l,j,d⟩ := second_three f n u k
  rcases le_total (key J) (key I) with h|h
  · exact ⟨I,u,J,p,k,l,d.symm,h,real_set b a m u i,real_set b a m p j,
      fun _ x _ y => fits_row b a m (u x) (p y)⟩
  exact ⟨J,p,I,u,l,k,d,h,real_set b a m p j,real_set b a m u i,
    fun _ x _ y => fits_row b a m (p x) (u y)⟩

theorem remaining_six {J : Vertices} (b : Bad G s) (a : SeesTwo G s) (m : v ∈ s)
    (n : (G.nbr s v).card = 12) (u : I ⊆ G.nbr s v) (p : J ⊆ G.nbr s v)
    (k : I.card = 3) (l : J.card = 3) (d : Disjoint I J) :
    let H := G.nbr s v
    let M := G.miss s v
    let R := H \ (I ∪ J)
    R.card = 6 ∧ (∀ x ∈ R, Live G H M (G.nbr M) x ∧
      ∀ y ∈ I ∪ J, Fits G M (G.nbr M) x y) ∧
    ∀ z, used (G.nbr M) (I ∪ J) z + used (G.nbr M) R z = used (G.nbr M) H z := by
  have t := union_subset u p
  dsimp only
  refine ⟨by rw [card_sdiff_of_subset t,card_union_of_disjoint d,k,l,n],?_,?_⟩
  · intro x e
    have hx := (mem_sdiff.mp e).1
    exact ⟨live_row b a m n hx,fun _ w => fits_row b a m hx (t w)⟩
  intro z
  rw [← used_add disjoint_sdiff,union_sdiff_of_subset t]

end A404254Lean.Term25
