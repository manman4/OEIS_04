import A403799Lean.Compact

/-! Decode the complete choices, not just their compact masks. -/
namespace A403799
open Finset
open scoped Classical

def writes (R : Label → RawRow) (e : Face) (i : Label) : Prop :=
  e ∈ (R i).singles ∨
  (∃ v s, s ∈ (R i).stars v ∧ e = s.erase v) ∨
  ∃ s ∈ (R i).arms, ∃ j v, s ∈ (R j).stars v ∧ e ∈ edges s ∧ v ∈ e

noncomputable def decode (R : Label → RawRow) : Paint := fun e =>
  if h : ∃ i, writes R e i then Classical.choose h else 0

variable {f : Paint} {m : Mark}

theorem raw_write (hf : Valid f) {e i} (h : writes (raw f m) e i) : f e = i := by
  rcases h with hs|⟨v,s,hs,rfl⟩|⟨s,hs,j,v,hv,he,ve⟩
  · exact (mem_filter.mp (show e ∈ loose f i from hs)).2
  · obtain ⟨p,_,a,rfl⟩ := raw_star.mp hs
    exact a
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp (show s ∈ packed (armSet f i) from hs)
    obtain ⟨q,hq,_,eq⟩ := raw_star.mp hv
    have same := support_inj f (by decide) hf (centered_all hq) (arm_mem f hp).1 eq
    subst q
    change e ∈ triEdges p at he
    rw [(base_facts f hq).2] at he
    rcases mem_insert.mp he with a|a
    · rw [a] at ve
      exact ((mem_erase.mp ve).1 rfl).elim
    · exact (arm_mem f hp).2 _ a

lemma decoder_hit (hf : Valid f) {e i} (hit : writes (raw f m) e i) :
    decode (raw f m) e = i := by
  have hx : ∃ j, writes (raw f m) e j := ⟨i,hit⟩
  rw [decode,dif_pos hx]
  exact (raw_write hf (Classical.choose_spec hx)).symm.trans (raw_write hf hit)

lemma bottom_hit (m : Mark) {v p} (hp : p ∈ centered f v) :
    support p ∈ (raw f m (f (base v p))).stars v :=
  raw_star.mpr ⟨p,hp,rfl,rfl⟩

theorem decode_restores (hf : Valid f) (m : Mark) :
    Restores f (decode (raw f m)) := by
  refine ⟨fun e he => decoder_hit hf (.inl (mem_filter.mpr ⟨he,rfl⟩)),
    fun v p hp => decoder_hit hf (.inr (.inl ⟨v,support p,bottom_hit m hp,rfl⟩)),?_⟩
  intro i p hp e he
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp (arm_mem f hp).1
  have hit : e ∈ triEdges p := by rw [(base_facts f hv).2]; exact mem_insert_of_mem he
  have ve : v ∈ e := (star_mem.mp ((mem_powersetCard.mp (mem_filter.mp hv).1).1 he)).1
  exact decoder_hit hf (.inr (.inr ⟨support p,mem_image_of_mem support hp,
    f (base v p),v,bottom_hit m hv,hit,ve⟩))

theorem decode_passes (hf : Valid f) (m : Mark) : passes (decode (raw f m)) = true := by
  obtain ⟨e,b,a⟩ := decode_restores hf m
  exact (passes_iff _).mpr (reconstruction (by decide) hf e b a)

end A403799
