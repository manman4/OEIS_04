import A403799Lean.Links
import A403799Lean.FivePoints

/-! Alternating cycles on the ten empty cells of two parallel classes. -/
namespace A403799
open Finset
variable {f : Paint} {i j : Fin 13}

abbrev Cell := PairSet 15 × PairSet 15
def zeros (f : Paint) (i j : Fin 13) :=
  ((armSet f i) ×ˢ (armSet f j)).filter fun z => Disjoint (support z.1) (support z.2)

lemma cover_inter {X Y : Type} [DecidableEq X] [Fintype X] {A : Finset Y} {F : Y → Finset X}
    (h : A.biUnion F = univ) (s : Finset X) : (A.biUnion fun q => s ∩ F q) = s := by
  ext v
  have hv : v ∈ A.biUnion F := h.symm ▸ mem_univ v
  simp only [mem_biUnion,mem_inter] at hv ⊢
  obtain ⟨q,hq,vq⟩ := hv
  exact ⟨fun ⟨_,_,a,_⟩ => a,fun a => ⟨q,hq,a,vq⟩⟩

set_option maxHeartbeats 500000 in
lemma zero_degree (hf : Valid f) (hj : j ∈ full f) (ne : i ≠ j)
    {p} (hp : p ∈ armSet f i) :
    ((armSet f j).filter fun q => Disjoint (support p) (support q)).card = 2 := by
  let A := armSet f j
  let F := fun q => support p ∩ support q
  have sz := (triple_in (arm_mem f hp).1).2
  have part : A.biUnion F = support p := cover_inter (parallel_cover f hf hj).2 _
  have dis : Set.PairwiseDisjoint (↑A : Set (PairSet 15)) F :=
    fun _ h _ g e => (arm_partition f (by decide) hf h g e).mono inter_subset_right inter_subset_right
  have cnt : ∀ q ∈ A, (if Disjoint (support p) (support q) then 1 else 0) + (F q).card = 1 := by
    intro q hq
    have ub := triangles_linear (by decide) hf (triple_in (arm_mem f hp).1)
      (triple_in (arm_mem f hq).1) (fun e => ne (arm_unique f (e ▸ hp) hq))
    unfold F
    split_ifs with hd
    · rw [disjoint_iff_inter_eq_empty.mp hd]; rfl
    · have nz := mt disjoint_iff_inter_eq_empty.mpr hd
      have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr nz)
      omega
  have eq := sum_congr (s₁ := A) rfl cnt
  rw [sum_add_distrib,← card_biUnion dis,part,sz,← sum_filter] at eq
  have cardA : A.card = 5 := (parallel_cover f hf hj).1
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,cardA] at eq
  change (A.filter (fun q => Disjoint (support p) (support q))).card = 2
  exact Nat.add_right_cancel (show (A.filter (fun q => Disjoint (support p) (support q))).card + 3 = 2 + 3 from eq)

lemma zero_row (hf : Valid f) (hj : j ∈ full f) (ne : i ≠ j)
    {p} (hp : p ∈ armSet f i) :
    ((zeros f i j).filter fun z => z.1 = p).card = 2 := by
  rw [← zero_degree hf hj ne hp]
  apply card_bij (fun z _ => z.2)
  · rintro ⟨a,b⟩ hz
    simp [zeros] at hz
    obtain ⟨⟨⟨_,hb⟩,hd⟩,rfl⟩ := hz
    exact mem_filter.mpr ⟨hb,hd⟩
  · exact fun a ha b hb e => Prod.ext
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) e
  · intro q hq
    exact ⟨(p,q),by simp [zeros,hp,(mem_filter.mp hq).1,(mem_filter.mp hq).2],rfl⟩

lemma zero_col (hf : Valid f) (hi : i ∈ full f) (ne : i ≠ j)
    {p} (hp : p ∈ armSet f j) :
    ((zeros f i j).filter fun z => z.2 = p).card = 2 := by
  rw [← zero_row hf hi ne.symm hp]
  apply card_bij (fun z _ => z.swap)
  · intro z hz; simpa [zeros,disjoint_comm,and_comm,and_left_comm,and_assoc] using hz
  · intro a _ b _ e; exact congrArg Prod.swap e
  · intro z hz
    exact ⟨z.swap,by simpa [zeros,disjoint_comm,and_comm,and_left_comm,and_assoc] using hz,rfl⟩

lemma fiber_matching {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (S : Finset X) (g : X → Y) (two : ∀ x ∈ S, (S.filter fun y => g y = g x).card = 2) :
    ∃ a, MatchingOn S a ∧ ∀ x ∈ S, g (a x) = g x := by
  have ex : ∀ x ∈ S, ∃! y, y ∈ S ∧ (g y = g x ∧ y ≠ x) := by
    intro x hx
    have hit : x ∈ S.filter (fun y => g y = g x) := mem_filter.mpr ⟨hx,rfl⟩
    obtain ⟨y,hy⟩ := card_eq_one.mp (show ((S.filter fun y => g y = g x).erase x).card = 1
      by rw [card_erase_of_mem hit,two x hx])
    have eq : ∀ z, z ∈ S ∧ (g z = g x ∧ z ≠ x) ↔ z = y := by
      intro z
      have eq' : z = y ↔ z ∈ ({y} : Finset X) := mem_singleton.symm
      rw [eq',← hy,mem_erase,mem_filter]
      tauto
    exact ⟨y,(eq y).mpr rfl,fun z => (eq z).mp⟩
  obtain ⟨a,ma,e⟩ := mate_of_unique S (fun x y => g y = g x ∧ y ≠ x)
    (fun _ _ h => ⟨h.1.symm,h.2.symm⟩) (fun _ _ h => h.2) ex
  exact ⟨a,ma,fun x hx => (e x hx).1⟩

def PairTypes (f : Paint) := ∀ i ∈ full f, ∀ j ∈ full f, i ≠ j →
  ∃ a b : Cell → Cell, ∃ L, let Z := zeros f i j
    MatchingOn Z a ∧ MatchingOn Z b ∧
    (∀ z ∈ Z, (a z).1 = z.1 ∧ (b z).2 = z.2) ∧ Rings a b Z L ∧ TwoShapes L

theorem pair_types (hf : Valid f) : PairTypes f := by
  intro i hi j hj ne
  let Z := zeros f i j
  have mem : ∀ z ∈ Z, z.1 ∈ armSet f i ∧ z.2 ∈ armSet f j :=
    fun z hz => mem_product.mp (mem_filter.mp hz).1
  have sz : Z.card = 10 := by
    rw [card_eq_sum_card_fiberwise (s := Z) (t := armSet f i)
      (f := Prod.fst) (fun z hz => (mem z hz).1)]
    have eq : ∀ p ∈ armSet f i, (Z.filter fun z => z.1 = p).card = 2 :=
      fun _ hp => zero_row hf hj ne hp
    rw [sum_congr rfl eq,sum_const,(parallel_cover f hf hi).1]; rfl
  obtain ⟨a,ma,ea⟩ := fiber_matching Z Prod.fst (fun z hz => zero_row hf hj ne (mem z hz).1)
  obtain ⟨b,mb,eb⟩ := fiber_matching Z Prod.snd (fun z hz => zero_col hf hi ne (mem z hz).2)
  have diff : ∀ z ∈ Z, a z ≠ b z := by
    intro z hz e
    exact ma.ne z hz (Prod.ext (ea z hz) (by rw [e]; exact eb z hz))
  obtain ⟨L,r,s,d⟩ := alternating_cycles ma mb diff
  exact ⟨a,b,L,ma,mb,fun z hz => ⟨ea z hz,eb z hz⟩,r,(cycle_shapes L d).2 (s.trans sz)⟩
end A403799
