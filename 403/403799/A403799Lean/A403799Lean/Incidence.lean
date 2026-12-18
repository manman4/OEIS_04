import A403799Lean.SmallValues

/-! Count incidences locally, by vertex, and by colour. -/
namespace A403799
open Finset
variable {n k : ℕ} (c : Coloring n k)

def localEdges (v : Fin n) (i : Fin k) := (star v).filter fun e => c e = i
def deg (v : Fin n) (i : Fin k) := (localEdges c v i).card
def countAt (v : Fin n) := (univ.filter fun i => deg c v i = 2).card
def missAt (v : Fin n) := (univ.filter fun i => deg c v i = 0).card
def numCenters (i : Fin k) := (univ.filter fun v => deg c v i = 2).card
def missing (i : Fin k) := (univ.filter fun v => deg c v i = 0).card

lemma local_pair {v : Fin n} {i : Fin k} {p : PairSet n}
    (hp : p ⊆ localEdges c v i) (h2 : p.card = 2) : p ∈ centered c v := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h2
  have h := (mem_filter.mp (hp (by simp : x ∈ ({x,y} : PairSet n)))).2
  have g := (mem_filter.mp (hp (by simp : y ∈ ({x,y} : PairSet n)))).2
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hp.trans (filter_subset _ _),by simp [hxy]⟩,
    by simp [h,g]⟩

lemma degree_le (hn : 4 ≤ n) (hc : Valid c) (v : Fin n) (i : Fin k) :
    deg c v i ≤ 2 := by
  by_contra! h
  obtain ⟨p,hp,h2⟩ := exists_subset_card_eq (show 2 ≤ (localEdges c v i).card from h.le)
  obtain ⟨b,hb,hbp⟩ := exists_of_ssubset
    (show p ⊂ localEdges c v i from ⟨hp,fun hsub => by have hh : deg c v i ≤ p.card := card_le_card hsub; omega⟩)
  have cp := local_pair c hp h2
  have ch := center_cherry cp
  obtain ⟨x,y,_,_,_,rfl,_⟩ := center_fields cp
  have ha : ({v,x} : Finset (Fin n)) ∈ ({{v,x},{v,y}} : PairSet n) := by simp
  obtain ⟨hb',eq⟩ := mem_filter.mp hb
  obtain ⟨hv,hb2⟩ := star_mem.mp hb'
  have eq' := (mem_filter.mp (hp ha)).2
  have ne : ({v,x} : Finset (Fin n)) ≠ b := by intro e; subst b; exact hbp ha
  have z := incident_repeat hn hc ch (a := {v,x}) (b := b)
    (by rw [support_pair]; exact mem_powersetCard.mpr ⟨subset_union_left,
      (star_mem.mp (mem_filter.mp (hp ha)).1).2⟩) hb2
    ⟨v,mem_inter.mpr ⟨by rw [support_pair]; simp,hv⟩⟩ ne (eq'.trans eq.symm)
  exact hbp (by rw [z]; simp)

lemma centered_image (hn : 4 ≤ n) (hc : Valid c) (v : Fin n) :
    centered c v = (univ.filter fun i => deg c v i = 2).image (localEdges c v) := by
  ext p
  constructor
  · intro hp
    have h2 := (mem_powersetCard.mp (mem_filter.mp hp).1).2
    obtain ⟨i,hi⟩ := card_eq_one.mp (mem_filter.mp hp).2
    have sub : p ⊆ localEdges c v i := by
      intro e he
      have hh := mem_image_of_mem c he
      rw [hi] at hh
      exact mem_filter.mpr ⟨(mem_powersetCard.mp (mem_filter.mp hp).1).1 he,
        mem_singleton.mp hh⟩
    have eq := eq_of_subset_of_card_le sub (h2.symm ▸ degree_le c hn hc v i)
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,eq.symm⟩
    rw [deg,← eq,h2]
  · intro hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact local_pair c (Subset.refl _) (mem_filter.mp hi).2

lemma centered_card (hn : 4 ≤ n) (hc : Valid c) (v : Fin n) :
    (centered c v).card = countAt c v := by
  rw [centered_image c hn hc v]
  apply card_image_iff.mpr
  intro i hi j _ he
  change i ∈ univ.filter (fun j => deg c v j = 2) at hi
  have h2 : deg c v i = 2 := (mem_filter.mp hi).2
  unfold deg at h2
  obtain ⟨e,he'⟩ := card_pos.mp (show 0 < (localEdges c v i).card by omega)
  have h := (mem_filter.mp he').2
  rw [he] at he'
  exact h.symm.trans (mem_filter.mp he').2

lemma degree_identity {ι : Type} [Fintype ι] (f : ι → ℕ) (h : ∀ i, f i ≤ 2) :
    (∑ i, f i) + (univ.filter fun i => f i = 0).card =
    Fintype.card ι + (univ.filter fun i => f i = 2).card := by
  have a : ∀ i, f i + (if f i = 0 then 1 else 0) =
      1 + (if f i = 2 then 1 else 0) := by
    intro i
    have := h i
    split_ifs <;> omega
  have b := sum_congr (s₁ := univ) rfl (fun i _ => a i)
  simpa [sum_add_distrib,← sum_filter] using b

theorem vertex_identity (hn : 4 ≤ n) (hc : Valid c) (v : Fin n) :
    n-1 + missAt c v = k + countAt c v := by
  have h := degree_identity (deg c v) (degree_le c hn hc v)
  have e : ∑ i, deg c v i = n-1 := by
    rw [← star_card v]
    exact (card_eq_sum_card_fiberwise (s := star v) (t := univ) (f := c)
      (fun x _ => mem_univ (c x))).symm
  rw [e,Fintype.card_fin] at h
  exact h

lemma switch_count {α β : Type} [Fintype α] [Fintype β]
    (P : α → β → Prop) [DecidableRel' : ∀ a b, Decidable (P a b)] :
    ∑ x, (univ.filter (P x)).card = ∑ y, (univ.filter fun x => P x y).card := by
  simp only [card_eq_sum_ones,sum_filter]
  rw [sum_comm]

lemma degree_sum (i : Fin k) : ∑ v, deg c v i = 2*(fibre c i).card := by
  have eq : ∀ v, localEdges c v i = (fibre c i).filter fun e => v ∈ e := by
    intro v
    ext e
    simp [localEdges,star_mem,fibre,edges,and_comm,and_left_comm]
  simp only [deg,eq,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  calc
    _ = ∑ _e ∈ fibre c i, 2 := by
      apply sum_congr rfl
      intro e he
      rw [← sum_filter]
      simpa using (mem_powersetCard.mp (mem_filter.mp he).1).2
    _ = _ := by simp [mul_comm]

theorem color_identity (hn : 4 ≤ n) (hc : Valid c) (i : Fin k) :
    2*(fibre c i).card + missing c i = n + numCenters c i := by
  have h := degree_identity (fun v => deg c v i) (fun v => degree_le c hn hc v i)
  rw [degree_sum,Fintype.card_fin] at h
  exact h

end A403799
