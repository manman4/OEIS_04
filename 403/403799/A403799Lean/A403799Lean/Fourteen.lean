import A403799Lean.Steiner
import A403799Lean.EqualityCase

/-! Arithmetic and structural constraints of the rooted search. -/
namespace A403799
open Finset
variable {n k : ℕ} (c : Coloring n k)

/-- Vertex sets used by the arms of a colour. -/
def armSet (i : Fin k) := (univ.filter fun v => deg c v i = 2).image
  (fun v => localEdges c v i)

lemma arm_mem {i : Fin k} {p} (h : p ∈ armSet c i) :
    p ∈ allCherries c ∧ (∀ e ∈ p, c e = i) := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  exact ⟨mem_biUnion.mpr ⟨v,mem_univ _,local_pair c (Subset.refl _) (mem_filter.mp hv).2⟩,
    fun e he => (mem_filter.mp he).2⟩

lemma arms_size (i : Fin k) : (armSet c i).card = numCenters c i := by
  apply card_image_iff.mpr
  intro v hv w hw eq
  change v ∈ univ.filter (fun v => deg c v i = 2) at hv
  change w ∈ univ.filter (fun v => deg c v i = 2) at hw
  by_contra hn
  have ha := local_pair c (v := v) (i := i) (Subset.refl _) (mem_filter.mp hv).2
  have hb := local_pair c (v := w) (i := i) (Subset.refl _) (mem_filter.mp hw).2
  change localEdges c v i = localEdges c w i at eq
  exact disjoint_left.mp (center_disjoint c (mem_univ v) (mem_univ w) hn) ha (eq.symm ▸ hb)

lemma arm_partition (hn : 4 ≤ n) (hc : Valid c) {i : Fin k} {p q}
    (hp : p ∈ armSet c i) (hq : q ∈ armSet c i) (ne : p ≠ q) :
    Disjoint (support p) (support q) := by
  obtain ⟨ap,cp⟩ := arm_mem c hp
  obtain ⟨aq,cq⟩ := arm_mem c hq
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp ap
  obtain ⟨w,_,hw⟩ := mem_biUnion.mp aq
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx
  obtain ⟨f,hf,hxf⟩ := mem_biUnion.mp hy
  have a : e ∈ triEdges p := by rw [(base_facts c hv).2]; exact mem_insert_of_mem he
  have b : f ∈ triEdges q := by rw [(base_facts c hw).2]; exact mem_insert_of_mem hf
  have d := disjoint_left.mp (triangle_disjoint c hn hc ap aq ne)
  have neq : e ≠ f := by intro eq; subst f; exact d a b
  have z := incident_repeat hn hc (center_cherry hv) a (mem_powersetCard.mp b).2
    ⟨x,mem_inter.mpr ⟨hx,hxf⟩⟩ neq ((cp e he).trans (cq f hf).symm)
  have hfp : f ∈ p := by rw [z]; simp
  exact d (by rw [(base_facts c hv).2]; exact mem_insert_of_mem hfp) b

def type310 (f : Coloring 14 12) := univ.filter fun i =>
  numCenters f i = 3 ∧ missing f i = 1 ∧ spare f i = 0

theorem count310 {f : Coloring 14 12} (hf : Valid f) :
    (type310 f).card = 9 ∨ ((type310 f).card = 8 ∧
      ∃ i, numCenters f i = 4 ∧ missing f i = 0 ∧ spare f i = 1) := by
  obtain ⟨t,u,_⟩ := rooted_of_twelve hf
  have eq := tight_equation f (by decide) (by decide) hf t
  have m := missing_total f
  simp only [fun v => (tight_vertex f (by decide) (by decide) hf t v).2] at m
  norm_num at m
  have w := (spare_total f).trans u
  let a := fun i => if numCenters f i = 3 ∧ missing f i = 1 ∧ spare f i = 0 then 1 else 0
  let z := fun i => if missing f i = 2 then 1 else 0
  let d := fun i => if numCenters f i = 4 ∧ missing f i = 0 ∧ spare f i = 1 then 1 else 0
  have h1 : ∀ i, 2*z i ≤ spare f i ∧ a i + 2*z i ≤ missing f i ∧
      1 + 2*missing f i ≤ spare f i + 3*a i + 3*z i ∧
      spare f i + 3*a i + 3*z i + 4*missing f i ≤ 7 + 6*z i ∧
      4 + 6*z i ≤ 4*missing f i + spare f i + 3*d i := by
    intro i
    have := eq i
    unfold a z d
    split_ifs <;> omega
  have A := sum_le_sum (s := univ) (fun i _ => (h1 i).1)
  have B := sum_le_sum (s := univ) (fun i _ => (h1 i).2.1)
  have C := sum_le_sum (s := univ) (fun i _ => (h1 i).2.2.1)
  have D := sum_le_sum (s := univ) (fun i _ => (h1 i).2.2.2.1)
  have E := sum_le_sum (s := univ) (fun i _ => (h1 i).2.2.2.2)
  have ha : ∑ i, a i = (type310 f).card := by simp [a,type310]
  simp only [sum_add_distrib,← mul_sum,ha,w,m,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at A B C D E
  by_cases h : (type310 f).card = 9
  · exact Or.inl h
  refine Or.inr ⟨by omega,?_⟩
  by_contra! no
  have hd : ∀ i, d i = 0 := by
    intro i; unfold d; split_ifs <;> grind
  have hd' : ∑ i, d i = 0 := by simp [hd]
  omega

end A403799
