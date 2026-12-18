import A403799Lean.Lift

/-! Assigning consecutive colour IDs to a recovered list of rows can
permute all the original colours, including the parallel classes. -/
namespace A403799
open Finset

theorem writes_permuted (R : Label → RawRow) (q : Equiv.Perm Label) (e i) :
    writes (R ∘ q) e i ↔ writes R e (q i) := by
  unfold writes
  simp only [Function.comp_apply]
  constructor
  · rintro (h|h|⟨s,hs,j,v,a,b,c⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨s,hs,q j,v,a,b,c⟩)
  · rintro (h|h|⟨s,hs,j,v,a,b,c⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨s,hs,q.symm j,v,by simpa using a,b,c⟩)

variable {f : Paint} {m : Mark}

lemma permuted_hit (hf : Valid f) (q : Equiv.Perm Label) {e i} (hit : writes (raw f m) e i) :
    q (decode (raw f m ∘ q) e) = i := by
  have hx : ∃ j, writes (raw f m ∘ q) e j :=
    ⟨q.symm i,(writes_permuted _ _ _ _).mpr (by simpa using hit)⟩
  rw [decode,dif_pos hx]
  exact (raw_write hf ((writes_permuted _ _ _ _).mp (Classical.choose_spec hx))).symm.trans
    (raw_write hf hit)

theorem permuted_passes (hf : Valid f) (m : Mark) (q : Equiv.Perm Label) :
    passes (decode (raw f m ∘ q)) = true := by
  have restored : Restores f (q ∘ decode (raw f m ∘ q)) := by
    refine ⟨fun e he => permuted_hit hf q (.inl (mem_filter.mpr ⟨he,rfl⟩)),
      fun v p hp => permuted_hit hf q (.inr (.inl ⟨v,support p,bottom_hit m hp,rfl⟩)),?_⟩
    intro i p hp e he
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp (arm_mem f hp).1
    have hit : e ∈ triEdges p := by rw [(base_facts f hv).2]; exact mem_insert_of_mem he
    have ve : v ∈ e := (star_mem.mp ((mem_powersetCard.mp (mem_filter.mp hv).1).1 he)).1
    exact permuted_hit hf q (.inr (.inr ⟨support p,mem_image_of_mem support hp,
      f (base v p),v,bottom_hit m hv,hit,ve⟩))
  obtain ⟨e,b,a⟩ := restored
  apply (passes_iff _).mpr
  intro s hs
  have val := reconstruction (by decide) hf e b a s hs
  rw [← image_image,card_image_of_injective _ q.injective] at val
  exact val

end A403799
