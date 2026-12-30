import A404254Lean.CommonExcluded

/-! Extract a triangle meeting each triangle in at least two vertices. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G T : Graph} {s u w : Vertices} {a b c : ℕ}

def block (T : Graph) (s u : Vertices) := u ⊆ s ∧ u.card = 3 ∧ T.clique u

theorem block_of_tri (t : T.tri u) (sub : u ⊆ s) :
    ∃ w ⊆ u, T.block s w := by
  obtain ⟨w,hw,cw,k⟩ := triangle_clique t
  exact ⟨w,hw,Subset.trans hw sub,cw,k⟩

theorem block.meet (h : G.hits s 6) (i : G.compl.block s u)
    (j : G.compl.block s w) : ∃ x ∈ u, x ∈ w := by
  by_contra! z
  have := complement_cliques_bound h i.1 j.1 (disjoint_left.mpr z) i.2.2 j.2.2
  rw [i.2.1,j.2.1] at this
  contradiction

theorem adjacent_not_all (hf : T.free s 4) (i : T.block s u) (ha : a ∈ s)
    (out : a ∉ u) (r : ∀ x ∈ u, T.adj a x) : False := by
  have k : T.clique (insert a u) := by
    intro x hx y hy n
    rcases mem_insert.mp hx with rfl|ux <;> rcases mem_insert.mp hy with rfl|uy
    · contradiction
    · exact r y uy
    · exact T.symm (r x ux)
    · exact i.2.2 ux uy n
  have e := hf _ (insert_subset ha i.1) k
  rw [card_insert_of_notMem out,i.2.1] at e
  contradiction

theorem third_exists (i : T.block s u) (ha : a ∈ u) (hb : b ∈ u) (ab : a ≠ b) :
    ∃ c ∈ u, c ≠ a ∧ c ≠ b ∧ u = {a,b,c} := by
  have hu := i.2.1
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < ((u.erase a).erase b).card by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ab.symm,hb⟩),card_erase_of_mem ha,hu]; decide)
  obtain ⟨cb,hc⟩ := mem_erase.mp hc
  obtain ⟨ca,hc⟩ := mem_erase.mp hc
  exact ⟨c,hc,ca,cb,(eq_of_subset_of_card_le (show ({a,b,c} : Vertices) ⊆ u by
    simp [insert_subset_iff,ha,hb,hc]) (by rw [triple_card ab ca.symm cb.symm,hu])).symm⟩

theorem supported (hf : G.compl.free s 4) (h : G.hits s 6)
    (i : G.compl.block s u) (ha : a ∈ u) (hb : b ∈ u) (ab : a ≠ b)
    (hc : c ∈ s) (outside : c ∉ u) (ca : G.compl.adj c a) (cb : G.compl.adj c b)
    (j : G.compl.block s w) (cw : c ∈ w) : a ∈ w ∨ b ∈ w := by
  obtain ⟨d,du,dw⟩ := block.meet h i j
  by_contra! e
  have da : d ≠ a := by rintro rfl; exact e.1 dw
  have db : d ≠ b := by rintro rfl; exact e.2 dw
  have eq : u = {a,b,d} :=
    (eq_of_subset_of_card_le (show ({a,b,d} : Vertices) ⊆ u by
      simp [insert_subset_iff,ha,hb,du]) (by rw [i.2.1,triple_card ab da.symm db.symm])).symm
  have cd : c ≠ d := fun z => outside (z.symm ▸ du)
  have f := j.2.2 cw dw cd
  apply adjacent_not_all hf i hc outside
  rw [eq]
  simp [ca,cb,f]

def core (T : Graph) (s : Vertices) (a b c : ℕ) : Prop :=
  T.block s {a,b,c} ∧ ∀ w, T.block s w →
    (a ∈ w ∧ b ∈ w) ∨ (a ∈ w ∧ c ∈ w) ∨ (b ∈ w ∧ c ∈ w)

theorem from_single (hf : G.free s 5) (h : G.hits s 6) (n : s.card = 14)
    (i : G.compl.block s u) (j : G.compl.block s w) (au : a ∈ u) (aw : a ∈ w)
    (single : ∀ x ∈ u, x ∈ w → x = a) : ∃ p q r, G.compl.core s p q r := by
  have f := fourteen_no_four hf h n.ge
  obtain ⟨r,hr,k⟩ := block_of_tri (exclude_common hf h n (i.1 au)) (erase_subset ..)
  have ar : a ∉ r := fun x => notMem_erase _ _ (hr x)
  obtain ⟨b,bu,br⟩ := block.meet h i k
  obtain ⟨c,cw,cr⟩ := block.meet h j k
  have ab : a ≠ b := fun e => ar (e.symm ▸ br)
  have ac : a ≠ c := fun e => ar (e.symm ▸ cr)
  have bw : b ∉ w := fun e => ab (single b bu e).symm
  have cu : c ∉ u := fun e => ac (single c e cw).symm
  have bc : b ≠ c := fun e => bw (e.symm ▸ cw)
  have x := i.2.2 au bu ab
  have y := j.2.2 aw cw ac
  have z := k.2.2 br cr bc
  have Q : G.compl.block s {a,b,c} := by
    refine ⟨by simp [insert_subset_iff,i.1 au,i.1 bu,j.1 cw],triple_card ab ac bc,?_⟩
    intro p hp q hq ne'
    simp only [mem_insert,mem_singleton] at hp hq
    have := G.compl.symm x
    have := G.compl.symm y
    have := G.compl.symm z
    grind
  refine ⟨a,b,c,Q,?_⟩
  intro t it
  obtain ⟨p,hp,pt⟩ := block.meet h Q it
  have sa := supported f h k br cr bc (i.1 au) ar x y it
  have sb := supported f h j aw cw ac (i.1 bu) bw (G.compl.symm x) z it
  have sc := supported f h i au bu ab (j.1 cw) cu (G.compl.symm y) (G.compl.symm z) it
  simp only [mem_insert,mem_singleton] at hp
  grind

theorem core_exists (hf : G.free s 5) (h : G.hits s 6) (n : s.card = 14) :
    ∃ p q r, G.compl.core s p q r := by
  obtain ⟨u,_,i⟩ := block_of_tri (fourteen_has_triangle hf n.ge) (Subset.refl _)
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := clique_tri i.2.2 i.2.1.ge
  have eq : u = {a,b,c} :=
    (eq_of_subset_of_card_le (show ({a,b,c} : Vertices) ⊆ u by simp [insert_subset_iff,ha,hb,hc])
      (by rw [i.2.1,triple_card (ne ab) (ne ac) (ne bc)])).symm
  by_contra z
  apply z
  refine ⟨a,b,c,eq ▸ i,?_⟩
  intro w j
  obtain ⟨p,pu,pw⟩ := block.meet h i j
  by_contra! bad
  apply z
  apply from_single hf h n i j pu pw
  intro x xu xw
  simp only [eq,mem_insert,mem_singleton] at pu xu
  grind

end A404254Lean.Graph
