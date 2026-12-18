import A403799Lean.Counting

/-! Direct injection of two distinct cherries per vertex into the packing. -/
namespace A403799
open Finset
variable {n k : ℕ} {c : Coloring n k}

def star (v : Fin n) : PairSet n :=
  (univ.erase v).image fun w => ({v,w} : Finset (Fin n))

lemma star_mem {v : Fin n} {e} : e ∈ star v ↔ v ∈ e ∧ e.card = 2 := by
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    have h' := (mem_erase.mp hw).1.symm
    simp [h']
  · rintro ⟨h,he⟩
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp he
    simp at h
    rcases h with rfl | rfl
    · exact mem_image.mpr ⟨y,by simp [hxy.symm],rfl⟩
    · exact mem_image.mpr ⟨x,by simp [hxy],pair_comm _ _⟩

lemma star_card (v : Fin n) : (star v).card = n - 1 := by
  rw [star,card_image_iff.mpr,card_erase_of_mem (mem_univ v)]
  · simp
  · intro x hx y hy h
    change x ∈ univ.erase v at hx
    change ({v,x} : Finset (Fin n)) = {v,y} at h
    have z : x ∈ ({v,y} : Finset (Fin n)) := by rw [← h]; simp
    simpa [(mem_erase.mp hx).1] using z

def centered (c : Coloring n k) (v : Fin n) : Finset (PairSet n) :=
  ((star v).powersetCard 2).filter fun p => (p.image c).card = 1

lemma center_fields {v : Fin n} {p} (hp : p ∈ centered c v) :
    ∃ x y : Fin n, x ≠ v ∧ y ≠ v ∧ x ≠ y ∧
      p = {{v,x},{v,y}} ∧ c {v,x} = c {v,y} := by
  obtain ⟨h,hi⟩ := mem_filter.mp hp
  obtain ⟨hs,h2⟩ := mem_powersetCard.mp h
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp h2
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (hs (show a ∈ ({a,b} : PairSet n) by simp))
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (hs (show b ∈ ({_,b} : PairSet n) by simp))
  refine ⟨x,y,(mem_erase.mp hx).1,(mem_erase.mp hy).1,?_,rfl,?_⟩
  · intro h; subst y; exact hab rfl
  · by_contra hh
    simp [hh] at hi

lemma center_cherry {v : Fin n} {p} (hp : p ∈ centered c v) : Cherry c p := by
  obtain ⟨x,y,hx,hy,hxy,rfl,he⟩ := center_fields hp
  have ne : ({v,x} : Finset (Fin n)) ≠ {v,y} := by
    intro h
    have h' : x ∈ ({v,y} : Finset (Fin n)) := by rw [← h]; simp
    simp [hx,hxy] at h'
  refine ⟨⟨{v,x},?_,{v,y},?_,ne,he,rfl⟩,?_⟩
  · simp [edges,hx.symm]
  · simp [edges,hy.symm]
  · rw [support_pair]
    simp [hx.symm,hy,hxy.symm]

lemma missing_base (hn : 4 ≤ n) (hc : Valid c) {v : Fin n} {p}
    (hp : p ∈ centered c v) : (star v |>.image c).card < k := by
  have ch := center_cherry hp
  obtain ⟨x,y,hx,hy,hxy,rfl,_⟩ := center_fields hp
  suffices c {x,y} ∉ (star v).image c by
    have h := card_le_univ (insert (c {x,y}) ((star v).image c))
    rw [card_insert_of_notMem this,Fintype.card_fin] at h
    omega
  intro h
  obtain ⟨b,hb,he⟩ := mem_image.mp h
  obtain ⟨hv,h2⟩ := star_mem.mp hb
  have hne : ∀ e : Finset (Fin n), v ∈ e → ({x,y} : Finset (Fin n)) ≠ e := by
    intro e hv' he'
    rw [← he'] at hv'
    simp [hx.symm,hy.symm] at hv'
  refine base_isolated hn hc ch (a := {x,y}) ?_ ?_ h2 ?_ (hne b hv) he.symm
  · rw [support_pair]
    simp [edges,hxy]
    intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp
  · simp [hne _ (show v ∈ ({v,x} : Finset (Fin n)) by simp),
      hne _ (show v ∈ ({v,y} : Finset (Fin n)) by simp)]
  · exact ⟨v,mem_inter.mpr ⟨by rw [support_pair]; simp,hv⟩⟩

lemma pair_in_star {v : Fin n} {S : PairSet n} (hs : S ⊆ star v)
    (h : (S.image c).card < S.card) : ∃ p ∈ centered c v, p ⊆ S := by
  have hn : ¬ Set.InjOn c ↑S := fun hi => (ne_of_lt h) (card_image_iff.mpr hi)
  unfold Set.InjOn at hn
  push Not at hn
  obtain ⟨x,hx,y,hy,he,hxy⟩ := hn
  have sub : ({x,y} : PairSet n) ⊆ S := by
    intro e he; simp at he; rcases he with rfl | rfl <;> assumption
  exact ⟨{x,y},mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans hs,by simp [hxy]⟩,
    by simp [he]⟩,sub⟩

theorem two_centers (hn : 4 ≤ n) (hc : Valid c) (hk : k + 2 ≤ n) (v : Fin n) :
    2 ≤ (centered c v).card := by
  have u := card_le_univ ((star v).image c)
  rw [Fintype.card_fin] at u
  obtain ⟨p,hp,hps⟩ := pair_in_star (c := c) (v := v) (S := star v)
    (Subset.refl _) (by rw [star_card]; omega)
  have hm := missing_base hn hc hp
  have h2 := (mem_powersetCard.mp (mem_filter.mp hp).1).2
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < p.card by omega)
  obtain ⟨q,hq,hqs⟩ := pair_in_star (c := c) (v := v) (S := (star v).erase e)
    (erase_subset _ _) (by
      have := card_le_card (image_mono c (erase_subset e (star v)))
      rw [card_erase_of_mem (hps he),star_card]; omega)
  have hne : p ≠ q := fun h => (mem_erase.mp (hqs (h ▸ he))).1 rfl
  exact le_trans (show 2 ≤ ({p,q} : Finset _).card by simp [hne])
    (card_le_card (by intro e he; simp at he; rcases he with rfl | rfl <;> assumption))

def allCherries (c : Coloring n k) := univ.biUnion (centered c)

theorem linear_lower (hn : 4 ≤ n) (hc : Valid c) (hk : k + 2 ≤ n) :
    2*n ≤ (allCherries c).card ∧ 3*(allCherries c).card ≤ n.choose 2 := by
  constructor
  · rw [allCherries,card_biUnion]
    · simpa [Nat.mul_comm] using sum_le_sum (s := univ)
        (fun v _ => two_centers hn hc hk v)
    · intro v _ w _ hne
      apply disjoint_left.mpr
      intro p hp hq
      obtain ⟨x,y,_,_,hxy,rfl,_⟩ := center_fields hp
      have hs := (mem_powersetCard.mp (mem_filter.mp hq).1).1
      have a := (star_mem.mp (hs (show ({v,x} : Finset (Fin n)) ∈ ({{v,x},{v,y}} : PairSet n) by simp))).1
      have b := (star_mem.mp (hs (show ({v,y} : Finset (Fin n)) ∈ ({{v,x},{v,y}} : PairSet n) by simp))).1
      simp [hne.symm] at a b
      exact hxy (a.symm.trans b)
  · apply packing_bound hn hc
    intro p hp
    obtain ⟨v,_,h⟩ := mem_biUnion.mp hp
    exact center_cherry h

theorem nine_to_twelve (lo : 9 ≤ n) (hi : n ≤ 12) : ¬ Feasible n (n-2) := by
  rintro ⟨c,hc⟩
  obtain ⟨a,b⟩ := linear_lower (by omega) hc (by omega)
  have h : n.choose 2 < 6*n := by interval_cases n <;> decide
  omega
end A403799
