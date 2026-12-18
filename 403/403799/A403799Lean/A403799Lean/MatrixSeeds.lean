import A403799Lean.Catalogue

/-! The finite matrix check has 2040 inputs. Transfer a row/column
normalization to the fifteen points and recover both omitted classes. -/
namespace A403799
open Finset
open scoped Classical

abbrev Axis := Fin 5
abbrev Board5 := Finset (Axis × Axis)
abbrev Grid := Point → Axis × Axis

def line5 (r : Point → Axis) (i : Axis) := univ.filter (fun x => r x = i)
def stripes (r : Point → Axis) := univ.image (line5 r)
def cells (g : Grid) : Board5 := univ.image g
def anchors5 (g : Grid) : Bundle :=
  {stripes (Prod.fst ∘ g),stripes (Prod.snd ∘ g)}

def RegularGrid (S : Board5) : Prop :=
  (∀ i, (univ.filter (fun j => (i,j) ∈ S)).card = 3) ∧
  (∀ j, (univ.filter (fun i => (i,j) ∈ S)).card = 3)

def MatrixCheck (model : Bool → Grid) : Prop :=
  ∀ S, RegularGrid S → ∃ (t : Bool) (r c : Equiv.Perm Axis),
    ∀ z ∈ S, (r z.1,c z.2) ∈ cells (model t)

lemma axis_labels (A : Blocks 15) (h : A.card = 5 ∧ A.biUnion id = univ ∧
    ∀ s ∈ A, s.card = 3) :
    ∃ r : Point → Axis, stripes r = A ∧ ∀ i, (line5 r i).card = 3 := by
  let e : ↥A ≃ Axis := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,h.1])
  have ex (x : Point) : ∃ s : ↥A, x ∈ s.val := by
    obtain ⟨s,hs,hx⟩ := mem_biUnion.mp (show x ∈ A.biUnion id by rw [h.2.1]; simp)
    exact ⟨⟨s,hs⟩,hx⟩
  choose b hb using ex
  let r : Point → Axis := fun x => e (b x)
  have sub (i) : line5 r i ⊆ (e.symm i).val := by
    intro x hx
    have eq : b x = e.symm i := e.apply_eq_iff_eq_symm_apply.mp (mem_filter.mp hx).2
    rw [← eq]; exact hb x
  have le (i) : (line5 r i).card ≤ 3 :=
    (card_le_card (sub i)).trans (h.2.2 _ (e.symm i).property).le
  have total : ∑ i, (line5 r i).card = 15 := by
    simpa [line5] using (card_eq_sum_card_fiberwise (s := univ) (t := univ)
      (f := r) (fun x _ => mem_univ (r x))).symm
  have sz (i) : (line5 r i).card = 3 := by
    have a := sum_le_sum (s := univ.erase i) (fun j _ => le j)
    rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at a
    rw [← add_sum_erase _ _ (mem_univ i)] at total
    have := le i
    simp only [nsmul_eq_mul,Nat.cast_id] at a
    omega
  have eq (i) := eq_of_subset_of_card_le (sub i) ((h.2.2 _ (e.symm i).property).le.trans (sz i).ge)
  refine ⟨r,?_,sz⟩
  ext s
  constructor
  · intro hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    rw [eq]; exact (e.symm i).property
  · intro hs
    exact mem_image.mpr ⟨e ⟨s,hs⟩,mem_univ _,by rw [eq,Equiv.symm_apply_apply]⟩

lemma line_transport {a b : Point → Axis} (p : Equiv.Perm Point) (r : Equiv.Perm Axis)
    (eq : ∀ x, b (p x) = r (a x)) : relabel p (stripes a) = stripes b := by
  have line (i) : transport p (line5 a i) = line5 b (r i) := by
    ext x
    obtain ⟨y,rfl⟩ := p.surjective x
    simp [transport,line5,eq]
  ext s
  simp only [relabel,stripes,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨_,(line i).symm⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := r.surjective j
    exact ⟨_,⟨i,rfl⟩,line i⟩

lemma row_size5 (a b : Point → Axis) (inj : Function.Injective fun x => (a x,b x))
    (i : Axis) : (univ.filter (fun j => (i,j) ∈ cells (fun x => (a x,b x)))).card =
      (line5 a i).card := by
  symm
  apply card_bij (fun x _ => b x)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨x,mem_univ _,Prod.ext (mem_filter.mp hx).2 rfl⟩⟩
  · intro x hx y hy eq
    exact inj (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq)
  · intro j hj
    obtain ⟨x,_,e⟩ := mem_image.mp (mem_filter.mp hj).2
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst e⟩,congrArg Prod.snd e⟩

theorem normalize_pair {model} (test : MatrixCheck model) {H : Bundle}
    (h : PartialFamily H) (size : H.card = 2) :
    ∃ (p : Equiv.Perm Point) (t : Bool), relabelFamily p H = anchors5 (model t) := by
  obtain ⟨A,B,ne,rfl⟩ := card_eq_two.mp size
  have ha : A ∈ ({A,B} : Bundle) := by simp
  have hb : B ∈ ({A,B} : Bundle) := by simp
  obtain ⟨a,ae,sa⟩ := axis_labels A (h.1 _ ha)
  obtain ⟨b,be,sb⟩ := axis_labels B (h.1 _ hb)
  let g : Grid := fun x => (a x,b x)
  have inj : Function.Injective g := by
    intro x y e
    have m : line5 a (a x) ∈ A := ae ▸ mem_image_of_mem (line5 a) (mem_univ (a x))
    have n : line5 b (b x) ∈ B := be ▸ mem_image_of_mem (line5 b) (mem_univ (b x))
    have bound := h.2 ha hb ne _ m _ n
    unfold Compatible at bound
    exact card_le_one_iff.mp bound (show x ∈ line5 a (a x) ∩ line5 b (b x) by simp [line5])
      (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(congrArg Prod.fst e).symm⟩,
        mem_filter.mpr ⟨mem_univ _,(congrArg Prod.snd e).symm⟩⟩)
  have reg : RegularGrid (cells g) := by
    refine ⟨fun i => (row_size5 a b inj i).trans (sa i),?_⟩
    intro j
    have rev : Function.Injective fun x => (b x,a x) := fun _ _ e =>
      inj (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))
    have eq (i) : (i,j) ∈ cells g ↔ (j,i) ∈ cells (fun x => (b x,a x)) := by
      simp [cells,g,and_comm]
    simp_rw [eq]
    exact (row_size5 b a rev j).trans (sb j)
  obtain ⟨t,r,c,place⟩ := test _ reg
  have ex (x) : ∃ y, model t y = (r (a x),c (b x)) := by
    obtain ⟨y,_,eq⟩ := mem_image.mp (place (g x) (mem_image_of_mem g (mem_univ x)))
    exact ⟨y,eq⟩
  choose f hf using ex
  have fi : Function.Injective f := by
    intro x y e
    have same := (hf x).symm.trans ((congrArg (model t) e).trans (hf y))
    exact inj (Prod.ext (r.injective (congrArg Prod.fst same)) (c.injective (congrArg Prod.snd same)))
  let p := Equiv.ofBijective f ⟨fi,Finite.injective_iff_surjective.mp fi⟩
  have ar := line_transport (a := a) (b := Prod.fst ∘ model t) p r (fun x => congrArg Prod.fst (hf x))
  have br := line_transport (a := b) (b := Prod.snd ∘ model t) p c (fun x => congrArg Prod.snd (hf x))
  rw [ae] at ar
  rw [be] at br
  exact ⟨p,t,by simp [relabelFamily,ar,br,anchors5]⟩

end A403799
