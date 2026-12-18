import A403799Lean.ClassKeys

/-! The two omitted classes can be ordered as rows and columns.
For any indexing of their blocks, the axis permutations enumerate
exactly the point relabellings mapping them to the two anchors. -/
namespace A403799
open Finset
open scoped Classical

lemma axes_iff {a b : Point → Axis} (size : ∀ i, (line5 a i).card = 3)
    (p : Equiv.Perm Point) :
    relabel p (stripes a) = stripes b ↔ ∃ r : Equiv.Perm Axis, ∀ x, b (p x) = r (a x) := by
  constructor
  · intro eq
    have ex (i) : ∃ j, line5 b j = transport p (line5 a i) := by
      have m : transport p (line5 a i) ∈ stripes b := by
        rw [← eq]
        exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ i))
      obtain ⟨j,_,e⟩ := mem_image.mp m
      exact ⟨j,e⟩
    choose r hr using ex
    have inj : Function.Injective r := by
      intro i j e
      have same : line5 a i = line5 a j := by
        apply Function.LeftInverse.injective (fun s => transport_undo p s)
        rw [← hr,← hr,e]
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (line5 a i).card by rw [size]; decide)
      have hy : x ∈ line5 a j := same ▸ hx
      exact (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    refine ⟨Equiv.ofBijective r ⟨inj,Finite.injective_iff_surjective.mp inj⟩,?_⟩
    intro x
    have hit : p x ∈ line5 b (r (a x)) := by
      rw [hr]
      exact mem_image_of_mem p (mem_filter.mpr ⟨mem_univ x,rfl⟩)
    exact (mem_filter.mp hit).2
  · rintro ⟨r,e⟩
    exact line_transport p r e

lemma oriented_key {model H k} (h : Emitted model H k) :
    ∃ (A B : Blocks 15) (p : Equiv.Perm Point), A ∈ H ∧ B ∈ H ∧ A ≠ B ∧
      relabel p A = stripes (Prod.fst ∘ model k.1) ∧
      relabel p B = stripes (Prod.snd ∘ model k.1) ∧ relabelFamily p (H \ {A,B}) = k.2 := by
  obtain ⟨D,p,sub,sz,eq,rest⟩ := h
  obtain ⟨A,B,ne,rfl⟩ := card_eq_two.mp sz
  have ha := sub (show A ∈ ({A,B} : Bundle) by simp)
  have hb := sub (show B ∈ ({A,B} : Bundle) by simp)
  have diff : relabel p A ≠ relabel p B :=
    fun e => ne (Function.LeftInverse.injective (fun s => relabel_undo p s) e)
  have ma : relabel p A ∈ anchors5 (model k.1) := by
    rw [← eq]
    exact mem_image_of_mem _ (by simp)
  have mb : relabel p B ∈ anchors5 (model k.1) := by
    rw [← eq]
    exact mem_image_of_mem _ (by simp)
  simp only [anchors5,mem_insert,mem_singleton] at ma mb
  rcases ma with a|a
  · exact ⟨A,B,p,ha,hb,ne,a,mb.resolve_left (fun b => diff (a.trans b.symm)),rest⟩
  · exact ⟨B,A,p,hb,ha,Ne.symm ne,mb.resolve_right (fun b => diff (a.trans b.symm)),a,
      by rwa [pair_comm]⟩

theorem grid_key_iff {model H k} (h : PartialFamily H) :
    Emitted model H k ↔ ∃ (a b : Point → Axis) (r c : Equiv.Perm Axis) (p : Equiv.Perm Point),
      stripes a ∈ H ∧ stripes b ∈ H ∧ stripes a ≠ stripes b ∧
      (∀ x, model k.1 (p x) = (r (a x),c (b x))) ∧
      relabelFamily p (H \ {stripes a,stripes b}) = k.2 := by
  constructor
  · intro e
    obtain ⟨A,B,p,ha,hb,ne,ea,eb,rest⟩ := oriented_key e
    obtain ⟨a,rfl,sa⟩ := axis_labels A (h.1 _ ha)
    obtain ⟨b,rfl,sb⟩ := axis_labels B (h.1 _ hb)
    obtain ⟨r,ar⟩ := (axes_iff sa p).mp ea
    obtain ⟨c,bc⟩ := (axes_iff sb p).mp eb
    exact ⟨a,b,r,c,p,ha,hb,ne,fun x => Prod.ext (ar x) (bc x),rest⟩
  · rintro ⟨a,b,r,c,p,ha,hb,ne,hf,rest⟩
    have ar := line_transport (a := a) (b := Prod.fst ∘ model k.1) p r
      (fun x => congrArg Prod.fst (hf x))
    have br := line_transport (a := b) (b := Prod.snd ∘ model k.1) p c
      (fun x => congrArg Prod.snd (hf x))
    exact ⟨{stripes a,stripes b},p,by
      intro A hA
      rcases mem_insert.mp hA with rfl|hA
      · exact ha
      · exact (mem_singleton.mp hA).symm ▸ hb,card_eq_two.mpr ⟨_,_,ne,rfl⟩,
      by simp [relabelFamily,ar,br,anchors5],rest⟩

end A403799
