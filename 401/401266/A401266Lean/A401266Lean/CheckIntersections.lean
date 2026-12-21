import A401266Lean.CheckOrders
import A401266Lean.SplitInput

/-! The third test orders matched pairs or starts with a triangle. In the fourth test the common missed sets are intersected with those avoiding the available labels. A forced triple claims each of its three pairs. -/

namespace A401266Lean
open Finset

variable {V T U : Points} {H : Family} {x y : ℕ}

namespace CheckIntersections
open CheckTriangles
variable {J I W : Points} {D B : Family} {r l : ℕ → Family}

def common (F : Family) (r : ℕ → Family) (J : Points) :=
  F.filter fun I => ∀ i ∈ J, I ∈ missed F (r i)

def extra (T J : Points) (D : Family) (l : ℕ → Family) :=
  T.filter fun z => ∃ p ∈ D, p ⊆ J ∧ p ∈ l z

theorem avoids {F : Family} :
    I ∈ common F r J ↔ I ∈ F ∧ ¬rowHit r J I := by
  simp only [common,missed,mem_filter,rowHit]
  grind

theorem step (F : Family) (r : ℕ → Family) (i : ℕ) (J : Points) :
    common F r (insert i J) = missed F (r i) ∩ common F r J := by
  ext I
  simp only [common,mem_filter,mem_inter,mem_insert]
  grind

theorem violation {k : ℕ} (mi : I ∈ targets T B k) :
    ¬covered15 r l D J I ↔
    I ∈ common (targets T B k) r J ∧ Disjoint I (extra T J D l) := by
  rw [avoids,disjoint_left]
  have sub : ∀ z ∈ I, z ∈ T := fun _ hz => (mem_targets.mp mi).1 hz
  simp only [extra,mem_filter,covered15]
  grind

theorem forced :
    forced15 T B r D J ↔ J.card = 3 ∧ (∀ p ∈ D, ¬p ⊆ J) ∧
      (common (targets T B 6) r J).Nonempty := by
  simp only [forced15,Finset.Nonempty,avoids]

theorem conflict (J I : Points) :
    2 ≤ (J ∩ I).card ↔ ∃ p ∈ J.powersetCard 2, p ∈ I.powersetCard 2 := by
  constructor
  · intro le
    obtain ⟨p,sub,cp⟩ := exists_subset_card_eq le
    exact ⟨p,mem_powersetCard.mpr ⟨sub.trans inter_subset_left,cp⟩,
      mem_powersetCard.mpr ⟨sub.trans inter_subset_right,cp⟩⟩
  · rintro ⟨p,hp,hq⟩
    obtain ⟨pj,cp⟩ := mem_powersetCard.mp hp
    exact cp ▸ card_le_card (subset_inter pj (mem_powersetCard.mp hq).1)

theorem partners (hole : ℕ → ℕ) (sorted : MonotoneOn hole W)
    (hi : x ∈ W) (hj : y ∈ W) (lt : x < y) :
    hole x = hole y ↔ ∀ i ∈ W, x ≤ i → i < y → hole i = hole y := by
  refine ⟨fun eq i hi' xi iy => le_antisymm (sorted hi' hj iy.le) ?_,
    fun all => all x hi le_rfl lt⟩
  rw [← eq]
  exact sorted hi hi' xi

end CheckIntersections

namespace CheckCycles
variable {S D : Points} {B G M : Family} {r : ℕ → Family} {l : Rows15.Labels}
  {i j k u v w : ℕ}

inductive Descending (rank : ℕ → ℕ) : Family → Prop where
  | empty : Descending rank ∅
  | step {p : Points} {R : Family} {x y : ℕ} (eq : p = {x,y}) (lt : rank y < rank x)
      (top : ∀ z ∈ R.biUnion id, rank z < rank x)
      (next : Descending rank R) : Descending rank (insert p R)

theorem order_pairs (m : PairsOn S M) (rank : ℕ → ℕ) (inj : Set.InjOn rank S) :
    Descending rank M := by
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    by_cases em : M = ∅
    · subst M; exact .empty
    have pos : (M.biUnion id).Nonempty :=
      card_pos.mp (by rw [m.union_card]; have := card_pos.mpr (nonempty_iff_ne_empty.mpr em); omega)
    obtain ⟨x,hx,top⟩ := exists_max_image _ rank pos
    obtain ⟨y,hy,ne,hp⟩ := (show PairsOn (M.biUnion id) M from
      ⟨fun p h _ hz => mem_biUnion.mpr ⟨p,h,hz⟩,m.size,m.sep⟩).partner rfl hx
    have lt (z : ℕ) (hz : z ∈ M.biUnion id) (neq : z ≠ x) :=
      lt_of_le_of_ne (top z hz) (fun e => neq (inj (m.union_sub hz) (m.union_sub hx) e))
    have g : PairsOn S (M.erase {x,y}) :=
      ⟨fun _ a => m.sub _ (mem_erase.mp a).2,fun _ a => m.size _ (mem_erase.mp a).2,
        fun _ a _ b => m.sep (mem_erase.mp a).2 (mem_erase.mp b).2⟩
    have recu := ih _ (erase_ssubset hp) g
    have rest : ∀ z ∈ (M.erase {x,y}).biUnion id, rank z < rank x := by
      intro z hz
      obtain ⟨q,hq,zq⟩ := mem_biUnion.mp hz
      obtain ⟨diff,qm⟩ := mem_erase.mp hq
      exact lt z (mem_biUnion.mpr ⟨q,qm,zq⟩)
        (fun e => disjoint_left.mp (m.sep qm hp diff) zq (by simp [e]))
    exact insert_erase hp ▸ Descending.step rfl (lt y hy ne.symm) rest recu

variable (g : CycleData T B S G r l)
include g

theorem hole (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    j ∈ missingPartners S G i ↔ ∃ z ∈ T, l i j z := by
  rw [missingPartners,g.outside.unused_iff hi,← g.rows.edges i hi j hj hne]
  exact ⟨fun m => ⟨hne,m⟩,And.right⟩

theorem only (hi : i ∈ S) (alone : missingPartners S G i = {j})
    (hu : u ∈ T) (lbl : l i j u) : T \ (r i).biUnion id = {u} := by
  have hj : j ∈ missingPartners S G i := by rw [alone]; simp
  obtain ⟨ne,js⟩ := mem_erase.mp (mem_sdiff.mp hj).1
  ext z
  rw [mem_sdiff,mem_singleton]
  constructor
  · rintro ⟨zt,miss⟩
    obtain ⟨b,bs,diff,lb⟩ := (g.rows.holes i hi z zt).mp miss
    have eq : b = j := mem_singleton.mp (alone ▸ (hole g hi bs diff).mpr ⟨z,zt,lb⟩)
    exact g.unique _ _ _ _ ne.symm (eq ▸ lb) lbl
  · rintro rfl
    exact ⟨hu,(g.rows.holes i hi _ hu).mpr ⟨j,js,ne.symm,lbl⟩⟩

theorem shared (hi : i ∈ S) (hj : j ∈ S) (ei : missingPartners S G i = {j})
    (ej : missingPartners S G j = {i}) :
    ∃ z ∈ T, l i j z ∧ T \ (r i).biUnion id = {z} ∧ T \ (r j).biUnion id = {z} := by
  have m : j ∈ missingPartners S G i := by rw [ei]; simp
  have ne := (mem_erase.mp (mem_sdiff.mp m).1).1.symm
  obtain ⟨z,zt,lz⟩ := (hole g hi hj ne).mp m
  exact ⟨z,zt,lz,only g hi ei zt lz,only g hj ej zt (g.sym _ _ _ lz)⟩

theorem triangle (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : j ∈ missingPartners S G i) (b : k ∈ missingPartners S G i)
    (c : k ∈ missingPartners S G j) :
    ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, l i j x ∧ l i k y ∧ l j k z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x,xt,lx⟩ := (hole g hi hj ij).mp a
  obtain ⟨y,yt,ly⟩ := (hole g hi hk ik).mp b
  obtain ⟨z,zt,lz⟩ := (hole g hj hk jk).mp c
  refine ⟨x,xt,y,yt,z,zt,lx,ly,lz,?_,?_,?_⟩
  · rintro rfl; exact jk (g.incident i hi x xt _ _ lx ly)
  · rintro rfl; exact ik (g.incident j hj x xt _ _ (g.sym _ _ _ lx) lz)
  · rintro rfl; exact ij (g.incident k hk y yt _ _ (g.sym _ _ _ ly) (g.sym _ _ _ lz))

theorem arm (hi : i ∈ S) (hu : u ∈ S)
    (mi : missingPartners S G i = {u,j,k}) (mu : missingPartners S G u = {i})
    (uj : u ≠ j) (uk : u ≠ k)
    (lx : l i j x) (ly : l i k y) :
    ∃ z ∈ T, l i u z ∧ (T \ (r i).biUnion id) \ {x,y} = {z} ∧ T \ (r u).biUnion id = {z} := by
  have iu : u ∈ missingPartners S G i := by rw [mi]; simp
  have ne := (mem_erase.mp (mem_sdiff.mp iu).1).1.symm
  obtain ⟨z,zt,lz⟩ := (hole g hi hu ne).mp iu
  refine ⟨z,zt,lz,?_,only g hu mu zt (g.sym _ _ _ lz)⟩
  ext a
  simp only [mem_sdiff,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨at',miss⟩,away⟩
    obtain ⟨b,hb,ib,lb⟩ := (g.rows.holes i hi a at').mp miss
    have bm := (hole g hi hb ib).mpr ⟨a,at',lb⟩
    rw [mi] at bm
    simp only [mem_insert,mem_singleton] at bm
    rcases bm with rfl|rfl|rfl
    · exact g.unique _ _ _ _ ib lb lz
    · exact (away (Or.inl (g.unique _ _ _ _ ib lb lx))).elim
    · exact (away (Or.inr (g.unique _ _ _ _ ib lb ly))).elim
  · rintro rfl
    refine ⟨⟨zt,(g.rows.holes i hi _ zt).mpr ⟨u,hu,ne,lz⟩⟩,?_⟩
    rintro (rfl|rfl)
    · exact uj (g.incident i hi _ zt _ _ lz lx)
    · exact uk (g.incident i hi _ zt _ _ lz ly)

theorem rel (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j) (hI : U ∈ targets T B 7)
    (mi : Free (r i) U) (mj : Free (r j) U) :
    j ∈ missingPartners S G i ∧ ∀ z, l i j z → z ∈ U := by
  obtain ⟨z,zu,lz⟩ := g.rows.double i hi j hj ij U hI mi mj
  exact ⟨(hole g hi hj ij).mpr ⟨z,(mem_targets.mp hI).1 zu,lz⟩,
    fun t lt => g.unique _ _ _ _ ij lz lt ▸ zu⟩


theorem matching (m : PairsOn S (unused G S)) (all : (unused G S).biUnion id = S)
    (rank : ℕ → ℕ) (inj : Set.InjOn rank S) :
    (unused G S).card = 4 ∧ Descending rank (unused G S) ∧
    ∀ i ∈ S, ∀ j ∈ S, paired (unused G S) i j →
      ∃ z ∈ T, l i j z ∧ T \ (r i).biUnion id = {z} ∧ T \ (r j).biUnion id = {z} := by
  have sz := m.union_card
  rw [all,g.points] at sz
  have one (x : ℕ) (xs : x ∈ S) (y : ℕ) (ys : y ∈ S) (p : paired (unused G S) x y) :
      missingPartners S G x = {y} := by
    ext z
    constructor
    · intro zm
      obtain ⟨ne,zs⟩ := mem_erase.mp (mem_sdiff.mp zm).1
      exact mem_singleton.mpr (m.rule.uniq _ xs _ zs _ ys
        ⟨ne.symm,(g.outside.unused_iff xs).mp zm⟩ p)
    · intro zy
      rw [mem_singleton.mp zy]
      exact (g.outside.unused_iff xs).mpr p.2
  exact ⟨by omega,order_pairs m rank inj,fun i hi j hj p =>
    shared g hi hj (one i hi j hj p) (one j hj i hi (m.rule.sym _ hi _ hj p))⟩

theorem low_order (profile : TriangleProfile S G D) (rank : ℕ → ℕ) (inj : Set.InjOn rank D) :
    ∃ i j k, D = {i,j,k} ∧ rank i > rank j ∧ rank j > rank k ∧
      ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, l i j x ∧ l i k y ∧ l j k z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨k,j,i,eq,kj,ji⟩ := order_three profile.2.1 rank inj
  have di : i ∈ D := by simp [eq]
  have dj : j ∈ D := by simp [eq]
  have dk : k ∈ D := by simp [eq]
  have jk := (ne_of_apply_ne rank kj.ne).symm
  have ij := (ne_of_apply_ne rank ji.ne).symm
  have ik := (ne_of_apply_ne rank (kj.trans ji).ne).symm
  exact ⟨i,j,k,eq.trans (by ext; simp only [mem_insert,mem_singleton]; grind),ji,kj,
    triangle g (profile.1 di) (profile.1 dj) (profile.1 dk) ij ik jk
      ((profile.2.2.2.1 i di).2 (mem_erase.mpr ⟨ij.symm,dj⟩))
      ((profile.2.2.2.1 i di).2 (mem_erase.mpr ⟨ik.symm,dk⟩))
      ((profile.2.2.2.1 j dj).2 (mem_erase.mpr ⟨jk.symm,dk⟩))⟩

end CheckCycles

end A401266Lean
