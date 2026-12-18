import A403799Lean.Filter31

/-! Convert each ordinary colour into a partition of the vertices into
three active five-sets. A five-set cannot be used by two different rows. -/
namespace A403799
open Finset
variable {n k : ℕ}
def bottoms (c : Coloring n k) (i : Fin k) (v : Fin n) :=
  (centered c v).filter fun p => c (base v p) = i
def fan (c : Coloring n k) (i : Fin k) (v : Fin n) :=
  (bottoms c i v).biUnion support

def Own (c : Coloring n k) (i : Fin k) (s : Finset (Fin n)) : Prop :=
  s.card = 5 ∧ (inside c s).Nonempty ∧
    ((inside c s).card = 1 ∧ (∀ p ∈ inside c s, p ∈ armSet c i ∧
      s \ support p ∈ outside c ∧ c (s \ support p) = i) ∨
     (inside c s).card = 2 ∧ ∃ v, inside c s = bottoms c i v)

lemma own_unique {c : Coloring n k} {s i j} (a : Own c i s) (b : Own c j s) : i = j := by
  obtain ⟨p,hp⟩ := a.2.1
  rcases a.2.2 with ⟨h,u⟩|⟨h,v,u⟩ <;> rcases b.2.2 with ⟨g,w⟩|⟨g,y,w⟩
  · exact arm_unique c (u p hp).1 (w p hp).1
  · omega
  · omega
  · have x : p ∈ bottoms c i v := u ▸ hp
    have z : p ∈ bottoms c j y := w ▸ hp
    obtain ⟨x1,x2⟩ := mem_filter.mp x
    obtain ⟨z1,z2⟩ := mem_filter.mp z
    have eq : v = y := by
      by_contra ne
      exact disjoint_left.mp (center_disjoint c (mem_univ v) (mem_univ y) ne) x1 z1
    subst y
    exact x2.symm.trans z2

lemma own_fan {c : Coloring n k} (hn : 4 ≤ n) (hc : Valid c) {i v}
    (h : baseCount c v i = 2) : Own c i (fan c i v) ∧ v ∈ fan c i v := by
  obtain ⟨p,q,ne,eq⟩ := card_eq_two.mp (show (bottoms c i v).card = 2 from h)
  have get : ∀ r ∈ bottoms c i v, r ∈ inside c (fan c i v) ∧ v ∈ support r := by
    intro r hr
    have a := (mem_filter.mp hr).1
    refine ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨v,mem_univ _,a⟩,
      fun _ hx => mem_biUnion.mpr ⟨r,hr,hx⟩⟩,?_⟩
    obtain ⟨x,y,_,_,_,rfl,_⟩ := center_fields a
    rw [support_pair]; simp
  obtain ⟨ap,x⟩ := get p (by rw [eq]; simp)
  obtain ⟨aq,y⟩ := get q (by rw [eq]; simp)
  have cp := triple_in (mem_filter.mp ap).1
  have cq := triple_in (mem_filter.mp aq).1
  have b := triangles_linear hn hc cp cq ne
  have t := card_union_add_card_inter (support p) (support q)
  have g := card_pos.mpr (show (support p ∩ support q).Nonempty from ⟨v,mem_inter.mpr ⟨x,y⟩⟩)
  rw [cp.2,cq.2] at t
  have e : fan c i v = support p ∪ support q := by
    unfold fan; rw [eq]; ext; simp
  have sz : (fan c i v).card = 5 := by rw [e]; omega
  have id := (five_points hn hc sz ap aq ne).2.2
  exact ⟨⟨sz,⟨p,ap⟩,Or.inr ⟨by rw [id]; simp [ne],v,id.trans eq.symm⟩⟩,
    (mem_filter.mp ap).2 x⟩

lemma own_mix {c : Coloring n k} (hn : 4 ≤ n) (hc : Valid c) {i p e}
    (hp : p ∈ armSet c i) (he : e ∈ outside c) (eq : c e = i) :
    Own c i (support p ∪ e) := by
  have a := alone_outside he
  have d := alone_disjoint hp a eq
  have mem := (arm_mem c hp).1
  have sz : (support p ∪ e).card = 5 := by
    rw [card_union_of_disjoint d,(triple_in mem).2,a.1]
  have sub : p ∈ inside c (support p ∪ e) := mem_filter.mpr ⟨mem,subset_union_left⟩
  have rem : (support p ∪ e) \ support p = e := by
    ext x; simp only [mem_sdiff,mem_union]
    have : x ∈ e → x ∉ support p := fun h => disjoint_left.mp d.symm h
    tauto
  have h := no_outside_pair hn hc sz sub (by rw [rem]; exact he)
  refine ⟨sz,⟨p,sub⟩,Or.inl ⟨by rw [h]; simp,?_⟩⟩
  intro q hq
  rw [h,mem_singleton] at hq
  subst q
  rw [rem]; exact ⟨hp,he,eq⟩

def ThreeBlocks (f : Coloring n k) (i : Fin k) (S : Finset (Finset (Fin n))) : Prop :=
  S.card = 3 ∧ S.biUnion id = univ ∧ ∀ s ∈ S, Own f i s

set_option maxHeartbeats 520000 in
theorem group_blocks {f : Coloring n k} {m : Fin n → Fin k} (hn : n = 15)
    (hf : Valid f) {i : Fin k} (e : numCenters f i = spare f i)
    (p : (univ.filter fun v => m v = i).card + spare f i = 3)
    (u : ∀ v, deg f v i = 0 ↔ m v = i)
    (x : ∀ v, baseCount f v i = if m v = i then 2 else 0) :
    ∃ S, ThreeBlocks f i S := by
  have lo : 4 ≤ n := by omega
  let A := armSet f i
  let W := (outside f).filter fun e => f e = i
  let V := univ.filter fun v => m v = i
  have ea : A.card = W.card := (arms_size f i).trans e
  let g : ↥A ≃ ↥W := Fintype.equivOfCardEq (by simpa using ea)
  let F := fun a : ↥A => support a.val ∪ (g a).val
  let S := V.image (fan f i) ∪ univ.image F
  have own : ∀ s ∈ S, Own f i s := by
    intro s hs
    rcases mem_union.mp hs with h|h
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      have a := (mem_filter.mp hv).2
      exact (own_fan (c := f) (i := i) (v := v) lo hf (by rw [x,a]; simp)).1
    · obtain ⟨a,_,rfl⟩ := mem_image.mp h
      obtain ⟨b,d⟩ := mem_filter.mp (g a).property
      exact own_mix lo hf a.property b d
  have cov : S.biUnion id = univ := by
    apply eq_univ_of_forall
    intro v
    have useFan : ∀ w, m w = i → v ∈ fan f i w → v ∈ S.biUnion id :=
      fun w a b => mem_biUnion.mpr ⟨_,mem_union_left _ (mem_image.mpr
        ⟨w,mem_filter.mpr ⟨mem_univ _,a⟩,rfl⟩),b⟩
    have useMix : ∀ a : ↥A, v ∈ F a → v ∈ S.biUnion id :=
      fun a h => mem_biUnion.mpr ⟨F a,mem_union_right _ (mem_image_of_mem _ (mem_univ a)),h⟩
    rcases component_cover lo hf i v with h|⟨q,hq,hv⟩|⟨d,hd,eq,hv⟩|⟨w,q,hq,eq,hv⟩
    · have a := (u v).mp h
      exact useFan v a (own_fan (c := f) (i := i) (v := v) lo hf (by rw [x,a]; simp)).2
    · exact useMix ⟨q,hq⟩ (mem_union_left _ hv)
    · let z : ↥W := ⟨d,mem_filter.mpr ⟨hd,eq⟩⟩
      apply useMix (g.symm z)
      unfold F; rw [g.apply_symm_apply]; exact mem_union_right _ hv
    · have a := base_missing f lo hf hq
      rw [eq] at a
      exact useFan w ((u w).mp a) (mem_biUnion.mpr
        ⟨q,mem_filter.mpr ⟨hq,eq⟩,(mem_erase.mp hv).2⟩)
  refine ⟨S,?_,cov,own⟩
  have low : (S.biUnion id).card ≤ ∑ s ∈ S, (id s).card := card_biUnion_le
  rw [cov,card_univ,Fintype.card_fin] at low; simp only [id_eq] at low; rw [sum_congr rfl (fun s h => (own s h).1)] at low
  simp at low
  have hi' : S.card ≤ V.card + (univ : Finset ↥A).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  rw [card_univ,Fintype.card_coe,ea] at hi'
  change V.card + W.card = 3 at p
  omega

theorem three_blocks {f : Paint} {m : Mark} (hf : Valid f) (hm : Marked f m)
    (ht : (full f).card = 3) {i} (hi : i ∈ rest f) (ho : ordinary f m i) :
    ∃ S, ThreeBlocks f i S := by
  obtain ⟨e,p,u,x⟩ := ordinary_profile hf hm ht hi ho
  exact group_blocks (f := f) (m := m) rfl hf e p u x

noncomputable def active (f : Paint) : Finset (Finset (Finset (Fin 15))) := by
  classical
  exact (univ : Finset (Finset (Finset (Fin 15)))).filter
    fun S => S.card = 3 ∧ S.biUnion id = univ ∧ ∀ s ∈ S, s.card = 5 ∧
      ((inside f s).card = 2 ∨ ((inside f s).card = 1 ∧
        ∀ p ∈ inside f s, p ∈ extras f ∧ s \ support p ∈ outside f))

lemma active_mem {f : Paint} {i} {S} (hi : i ∈ rest f) (h : ThreeBlocks f i S) :
    S ∈ active f := by
  refine mem_filter.mpr ⟨mem_univ _,h.1,h.2.1,?_⟩
  intro s hs
  obtain ⟨a,_,h'⟩ := h.2.2 s hs
  refine ⟨a,?_⟩
  rcases h' with ⟨sz,w⟩ | ⟨sz,_⟩
  · refine Or.inr ⟨sz,?_⟩
    intro p hp
    obtain ⟨ha,hb,_⟩ := w p hp
    refine ⟨mem_sdiff.mpr ⟨(mem_filter.mp hp).1,?_⟩,hb⟩
    intro t
    obtain ⟨j,hj,q⟩ := mem_biUnion.mp t
    exact (mem_sdiff.mp hi).2 ((arm_unique f q ha) ▸ hj)
  · exact Or.inl sz

theorem partition_bound {f : Paint} {m : Mark} (hf : Valid f) (hm : Marked f m)
    (ht : (full f).card = 3) (S : Finset (Fin 13)) (sub : S ⊆ rest f)
    (ord : ∀ i ∈ S, ordinary f m i) : S.card ≤ (active f).card := by
  have get : ∀ i ∈ S, ∃ P, ThreeBlocks f i P :=
    fun i hi => three_blocks hf hm ht (sub hi) (ord i hi)
  choose! P hP using get
  have h : Set.InjOn P ↑S := by
    intro i hi j hj eq
    obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (P i).card by rw [(hP i hi).1]; decide)
    exact own_unique ((hP i hi).2.2 s hs) ((hP j hj).2.2 s (eq ▸ hs))
  rw [← card_image_iff.mpr h]
  apply card_le_card
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact active_mem (sub hi) (hP i hi)

theorem fast_threshold {f : Paint} {m : Mark} (hf : Valid f) (hm : Marked f m)
    (ht : (full f).card = 3) :
    ((allCherries f).card = 30 → 10 ≤ (active f).card) ∧
    ((allCherries f).card = 31 → 8 ≤ (active f).card) := by
  constructor
  · intro b
    have h := partition_bound hf hm ht (rest f) (Subset.refl _) (fun i _ => filter30 hf hm b i)
    rw [rest,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,ht] at h
    exact h
  · intro b
    exact (filter31 hf hm ht b).2.trans
      (partition_bound hf hm ht _ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2))

end A403799
