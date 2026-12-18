import A403799Lean.Relabel

/-! Relabel the colouring itself. Thus all hypotheses about the
projection can be regenerated in the coordinates of a representative. -/
namespace A403799
open Finset
variable {n k : ℕ} (p : Equiv.Perm (Fin n)) (f : Coloring n k)

def push := rename p.symm (Equiv.refl (Fin k)) f

lemma push_valid (hf : Valid f) : Valid (push p f) := valid_rename _ _ hf

lemma push_local (v : Fin n) (i : Fin k) :
    localEdges (push p f) (p v) i = relabel p (localEdges f v i) := by
  ext e
  simp only [localEdges,mem_filter,star_mem,relabel,mem_image]
  constructor
  · rintro ⟨⟨hv,sz⟩,eq⟩
    refine ⟨transport p.symm e,⟨⟨?_,?_⟩,eq⟩,?_⟩
    · exact mem_image.mpr ⟨p v,hv,p.symm_apply_apply v⟩
    · rwa [transport,card_image_of_injective _ p.symm.injective]
    · exact transport_undo p.symm e
  · rintro ⟨a,⟨⟨h,sz⟩,eq⟩,rfl⟩
    refine ⟨⟨mem_image_of_mem p h,by rwa [transport,card_image_of_injective _ p.injective]⟩,?_⟩
    change f (transport p.symm (transport p a)) = i
    rwa [transport_undo]

lemma push_deg (v : Fin n) (i : Fin k) :
    deg (push p f) (p v) i = deg f v i := by
  unfold deg
  rw [push_local,relabel,card_image_of_injective]
  exact Function.LeftInverse.injective (fun e => transport_undo p e)

lemma push_support (A : PairSet n) : support (relabel p A) = transport p (support A) := by
  ext x
  simp only [support,relabel,transport,mem_biUnion,mem_image,id_eq]
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,hx⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact ⟨v,⟨e,he,hv⟩,rfl⟩
  · rintro ⟨v,⟨e,he,hv⟩,rfl⟩
    exact ⟨_,⟨e,he,rfl⟩,mem_image.mpr ⟨v,hv,rfl⟩⟩

lemma push_centers (i : Fin k) :
    (univ.filter fun v => deg (push p f) v i = 2) =
    (univ.filter fun v => deg f v i = 2).image p := by
  ext v
  obtain ⟨u,rfl⟩ := p.surjective v
  simp [push_deg,p.injective.eq_iff]

lemma push_arms (i : Fin k) :
    armSet (push p f) i = (armSet f i).image (relabel p) := by
  rw [armSet,push_centers,image_image,armSet,image_image]
  exact image_congr fun v _ => push_local p f v i

lemma push_packed (i : Fin k) :
    packed (armSet (push p f) i) = relabel p (packed (armSet f i)) := by
  rw [packed,push_arms,image_image,relabel,packed,image_image]
  exact image_congr fun s _ => push_support p s

def classes (c : Paint) := (full c).image fun i => packed (armSet c i)

theorem push_classes (q : Equiv.Perm (Fin 15)) (c : Paint) :
    classes (push q c) = relabelFamily q (classes c) := by
  have eq : full (push q c) = full c := by
    ext i
    simp only [full,mem_filter,numCenters,push_centers,card_image_of_injective _ q.injective]
  rw [classes,eq,relabelFamily,classes,image_image]
  exact image_congr fun i _ => push_packed q c i

lemma push_triangles (hn : 4 ≤ n) (hf : Valid f) :
    packed (allCherries (push p f)) = relabel p (packed (allCherries f)) := by
  have eq : ∀ g : Coloring n k, Valid g →
      packed (allCherries g) = univ.biUnion (fun i => packed (armSet g i)) := by
    intro g hg
    ext s
    simp only [packed,mem_image,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨i,hi⟩ := arm_exists g hn hg ha
      exact ⟨i,a,hi,rfl⟩
    · rintro ⟨i,a,ha,rfl⟩
      exact ⟨a,(arm_mem g ha).1,rfl⟩
  rw [eq _ (push_valid p f hf),eq f hf]
  simp_rw [push_packed]
  unfold relabel
  ext s
  simp only [mem_biUnion,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,a,ha,rfl⟩
    exact ⟨a,⟨i,ha⟩,rfl⟩
  · rintro ⟨a,⟨i,ha⟩,rfl⟩
    exact ⟨i,a,ha,rfl⟩
end A403799
