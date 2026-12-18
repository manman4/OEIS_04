import A403799Lean.RowParts

/-! The exceptional rows of the 74-column test. All named pieces are
members of the same exact partition. An ordinary remainder is either a
two-base fan or the one unused arm triple paired with an outside edge. -/
namespace A403799
open Finset
variable {f : Paint} {m : Mark} {i : Fin 13}

def extraAt (f : Paint) (m : Mark) (i : Fin 13) (v : Point) :=
  baseCount f v i - if m v = i then 2 else 0

lemma local_star (hm : Marked f m) (i : Fin 13) (v : Point) :
    baseCount f v i = (if m v = i then 2 else 0) + extraAt f m i v := by
  unfold extraAt
  split_ifs with h
  · have := (hm v).1
    rw [h] at this
    omega
  · omega

lemma extra_sum (hm : Marked f m) (i : Fin 13) :
    ∑ v, extraAt f m i v = excess f m i := by
  have e := sum_congr (s₁ := univ) rfl (fun v _ => local_star hm i v)
  rw [sum_add_distrib,← sum_filter] at e
  unfold excess
  rw [e]
  simp [marks,mul_comm]

lemma star_limits (hf : Valid f) (hm : Marked f m) (hi : i ∈ rest f) (v : Point)
    (hv : v ∈ holes f i) :
    let j := baseCount f v i
    let r := (allCherries f).card - 30
    let D := (full f).card - 2
    (m v = i → 2 ≤ j ∧ j ≤ 2+r ∧ j-1 ≤ 3*D) ∧
    (m v ≠ i → 1 ≤ r ∧ j ≤ r ∧ j+2 ≤ 3*D) := by
  dsimp
  have x := single_le_sum (s := univ) (f := extraAt f m i)
    (fun _ _ => Nat.zero_le _) (mem_univ v)
  rw [extra_sum hm] at x
  have a := single_le_sum (s := univ) (f := excess f m) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have b := single_le_sum (s := univ) (f := unmarked f m) (fun _ _ => Nat.zero_le _) (mem_univ i)
  obtain ⟨u,e,_⟩ := totals f m hf hm
  have d := (max_defect f m hf hm i hi).2
  have z := (row_budget f m hf hm i).2.1
  have g := local_star hm i v
  constructor
  · intro mv
    rw [if_pos mv] at g
    have pos : 0 < marks m i := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,mv⟩⟩
    omega
  · intro mv
    rw [if_neg mv] at g
    have less : marks m i < missing f i := by
      apply card_lt_card
      refine ⟨?_,fun h => mv (mem_filter.mp (h hv)).2⟩
      intro w hw
      have mw := (mem_filter.mp hw).2
      exact mem_filter.mpr ⟨mem_univ _,mw ▸ (hm w).2⟩
    have pos : 0 < unmarked f m i := Nat.sub_pos_of_lt less
    omega

def Remainder5 (f : Paint) (i : Fin 13) (v : Point) (k : ℕ) :=
  ∃ A ⊆ armSet f i, A.card = k ∧
    ((A = armSet f i ∧ spare f i = 0 ∧
      ∃ w ∈ holes f i, w ≠ v ∧ baseCount f w i = 2 ∧ Own f i (blockAt f i w)) ∨
     (∃ p ∈ armSet f i, A = (armSet f i).erase p ∧
       ∃ e, loose f i = {e} ∧ Own f i (support p ∪ e)))

lemma mixed_of_single {n k : ℕ} {c : Coloring n k} {i : Fin k} {p e}
    (hn : 4 ≤ n) (hc : Valid c) (hp : p ∈ armSet c i)
    (he : ((outside c).filter fun x => c x = i) = {e}) : Own c i (support p ∪ e) := by
  have a := mem_filter.mp (show e ∈ (outside c).filter (fun x => c x = i) by rw [he]; simp)
  exact own_mix hn hc hp a.1 a.2

set_option maxHeartbeats 420000 in
lemma remainder_five (hf : Valid f) {v : Point} (hv : v ∈ holes f i) (k : ℕ)
    (a : numCenters f i = k + spare f i) (d : missing f i + spare f i = 2)
    (other : ∀ w ∈ holes f i, w ≠ v → baseCount f w i = 2) :
    Remainder5 f i v k := by
  have pos : 0 < missing f i := card_pos.mpr ⟨v,hv⟩
  have sz := arms_size f i
  by_cases s : spare f i = 0
  · have non : 0 < ((holes f i).erase v).card := by
      rw [card_erase_of_mem hv]; change 0 < missing f i - 1; omega
    obtain ⟨w,hw⟩ := card_pos.mp non
    obtain ⟨ne,mem⟩ := mem_erase.mp hw
    have b := other w mem ne
    obtain ⟨own,hit⟩ := own_fan (c := f) (v := w) (i := i) (by decide) hf b
    exact ⟨_,Subset.refl _,by omega,Or.inl ⟨rfl,s,w,mem,ne,b,by
      rwa [blockAt,insert_eq_of_mem hit]⟩⟩
  · obtain ⟨e,he⟩ := card_eq_one.mp (show (loose f i).card = 1 from
      (show spare f i = 1 by omega))
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (armSet f i).card by omega)
    have good := mixed_of_single (n := 15) (k := 13) (c := f) (i := i) (p := p)
      (e := e) (by decide) hf hp he
    refine ⟨(armSet f i).erase p,erase_subset p _,?_,Or.inr ⟨p,hp,rfl,e,he,?_⟩⟩
    · rw [card_erase_of_mem hp]; omega
    · exact good

def Geometry31 (f : Paint) (m : Mark) (i : Fin 13) :=
  (ordinary f m i ∧ ∃ S, ThreeBlocks f i S) ∨
  ∃ v ∈ holes f i,
    (m v = i ∧ baseCount f v i = 3 ∧ (blockAt f i v).card = 7 ∧ Remainder5 f i v 1) ∨
    (m v ≠ i ∧ baseCount f v i = 0 ∧ (blockAt f i v).card = 1 ∧ Remainder5 f i v 3) ∨
    (m v ≠ i ∧ baseCount f v i = 1 ∧ (blockAt f i v).card = 3 ∧
      (armSet f i).card = 4 ∧ spare f i = 0 ∧ missing f i = 1)

set_option maxHeartbeats 1100000 in
theorem geometry31 (hf : Valid f) (hm : Marked f m) (ht : (full f).card = 3)
    (hb : (allCherries f).card = 31) (i) (hi : i ∈ rest f) : Geometry31 f m i := by
  have marked : ∀ w, m w = i → w ∈ holes f i := fun w e =>
    mem_filter.mpr ⟨mem_univ _,e ▸ (hm w).2⟩
  have mu : missing f i = marks m i + unmarked f m i := by
    have := (mark_le f m hm i).1; unfold unmarked; omega
  let U := holes f i \ (univ.filter fun v => m v = i)
  have sz : U.card = unmarked f m i := card_sdiff_of_subset
    (fun w hw => marked w (mem_filter.mp hw).2)
  have single : excess f m i = 1 → ∃ v ∈ holes f i, extraAt f m i v = 1 ∧
      ∀ w, w ≠ v → extraAt f m i w = 0 := by
    intro e
    have h := (extra_sum hm i).trans e
    obtain ⟨v,hv⟩ : ∃ v, 0 < extraAt f m i v := by
      by_contra! no
      rw [sum_eq_zero (fun v _ => Nat.eq_zero_of_le_zero (no v))] at h
      exact Nat.zero_ne_one h
    rw [← add_sum_erase _ _ (mem_univ v)] at h
    have l := local_star hm i v
    refine ⟨v,positive_missing hf (by omega),by omega,?_⟩
    intro w ne
    have := single_le_sum (s := univ.erase v) (f := extraAt f m i)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,mem_univ w⟩)
    omega
  rcases (filter31 hf hm ht hb).1 i hi with h|⟨u,x,b,p,_⟩|⟨u,x,b,p⟩|⟨u,x,b,p,w⟩
  · exact Or.inl ⟨⟨h.1,h.2.1⟩,three_blocks hf hm ht hi ⟨h.1,h.2.1⟩⟩
  · obtain ⟨v,hv,ev,other⟩ := single x
    have allm : ∀ w ∈ holes f i, m w = i := by
      intro w hw
      by_contra ne
      have hit : w ∈ U := mem_sdiff.mpr ⟨hw,by simp [ne]⟩
      have := card_pos.mpr (show U.Nonempty from ⟨w,hit⟩)
      omega
    have g := local_star hm i v
    rw [if_pos (allm v hv),ev] at g
    refine Or.inr ⟨v,hv,Or.inl ⟨allm v hv,g,by rw [block_size hf,g],
      remainder_five hf hv 1 (by omega) (by omega) ?_⟩⟩
    intro z hz ne
    rw [local_star hm i z,if_pos (allm z hz),other z ne]
  · obtain ⟨v,hv⟩ := card_eq_one.mp (sz.trans u)
    have hit := mem_sdiff.mp (show v ∈ U by rw [hv]; simp)
    have ne : m v ≠ i := fun e => hit.2 (mem_filter.mpr ⟨mem_univ _,e⟩)
    have zero : ∀ w, extraAt f m i w = 0 := by
      intro w
      have s := single_le_sum (s := univ) (f := extraAt f m i)
        (fun _ _ => Nat.zero_le _) (mem_univ w)
      rw [extra_sum hm,x] at s
      omega
    have g := local_star hm i v
    rw [if_neg ne,zero] at g
    refine Or.inr ⟨v,hit.1,Or.inr (Or.inl ⟨ne,g,by rw [block_size hf,g],
      remainder_five hf hit.1 3 (by omega) (by omega) ?_⟩)⟩
    intro z hz zn
    have eq : m z = i := by
      by_contra no
      have a : z ∈ U := mem_sdiff.mpr ⟨hz,by simp [no]⟩
      rw [hv,mem_singleton] at a
      exact zn a
    rw [local_star hm i z,if_pos eq,zero]
  · obtain ⟨v,hv,ev,_⟩ := single x
    have ne : m v ≠ i := by
      intro e
      have := card_pos.mpr (show (univ.filter fun w => m w = i).Nonempty from
        ⟨v,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
      unfold marks at p; omega
    have g := local_star hm i v
    rw [if_neg ne,ev] at g
    exact Or.inr ⟨v,hv,Or.inr (Or.inr ⟨ne,g,by rw [block_size hf,g],
      (arms_size f i).trans b,w,by omega⟩)⟩
end A403799
