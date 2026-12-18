import A403799Lean.GeneratedRows

/-! Columns on the packing, without any input colouring. The base
column names the triangle, never its chosen centre. -/
namespace A403799
open Finset
abbrev Token := Face ⊕ Tile
abbrev Stamp := Finset Token × ℕ × ℕ × ℕ

def slots (T X W : Blocks 15) : Finset Token :=
  T.disjSum (X.disjSum (W.disjSum univ))

def compress (a : RawRow) : Stamp :=
  ⟨(univ.biUnion a.stars).disjSum (a.arms.disjSum (a.singles.disjSum a.marks)),
    cost3 a / 3,uCost a,xCost a⟩

def token {f : Paint} : Column f → Token
  | .bottom _ p _ => .inl (support p)
  | .arm p _ => .inr (.inl (support p))
  | .edge e _ => .inr (.inr (.inl e))
  | .mark v => .inr (.inr (.inr v))

variable {f : Paint} {m : Mark}

lemma raw_star {v : Point} {s : Face} {i : Label} :
    s ∈ (raw f m i).stars v ↔
      ∃ p ∈ centered f v, f (base v p) = i ∧ support p = s := by
  simp [raw,packed,bottoms,and_assoc]

lemma centered_all {v : Point} {p : PairSet 15} (hp : p ∈ centered f v) :
    p ∈ allCherries f := mem_biUnion.mpr ⟨v,mem_univ _,hp⟩

lemma role_unique (hf : Valid f) {v w : Point} {p q : PairSet 15}
    (hp : p ∈ centered f v) (hq : q ∈ centered f w) (eq : support p = support q) :
    p = q ∧ v = w := by
  have e := support_inj f (by decide) hf (centered_all hp) (centered_all hq) eq
  subst q
  exact ⟨rfl,by_contra fun ne => disjoint_left.mp
    (center_disjoint f (mem_univ v) (mem_univ w) ne) hp hq⟩

theorem token_correct (hf : Valid f) (m : Mark) (i : Label) (x : Column f) :
    token x ∈ (compress (raw f m i)).1 ↔ covers f m i x := by
  cases x with
  | bottom v p hp =>
    simp [compress,token,covers,raw_star]
    constructor
    · rintro ⟨w,q,hq,c,e⟩
      obtain ⟨rfl,rfl⟩ := role_unique hf hq hp e
      exact c
    · intro c; exact ⟨v,p,hp,c,rfl⟩
  | arm p hp =>
    simp [compress,token,raw,packed,covers]
    constructor
    · rintro ⟨q,hq,e⟩
      have eq := support_inj f (by decide) hf (arm_mem f hq).1 (mem_sdiff.mp hp).1 e
      exact eq ▸ hq
    · intro h; exact ⟨p,h,rfl⟩
  | edge e he => simp [compress,token,raw,loose,covers,he]
  | mark v => simp [compress,token,raw,covers]

def board (f : Paint) :=
  slots (packed (allCherries f)) (packed (extras f)) (outside f)

lemma token_onto (z : Token) (hz : z ∈ board f) : ∃ x : Column f, token x = z := by
  rcases z with s|s|e|v
  · have h : s ∈ packed (allCherries f) := by simpa [board,slots] using hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hp
    exact ⟨.bottom v p hv,rfl⟩
  · have h : s ∈ packed (extras f) := by simpa [board,slots] using hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact ⟨.arm p hp,rfl⟩
  · exact ⟨.edge e (by simpa [board,slots] using hz),rfl⟩
  · exact ⟨.mark v,rfl⟩

lemma within_board (m : Mark) {i} (hi : i ∈ rest f) :
    (compress (raw f m i)).1 ⊆ board f := by
  rintro (s|s|e|v)
  · simp [compress,board,slots,raw_star]
    rintro w p hp _ rfl
    exact mem_image_of_mem support (centered_all hp)
  · simp [compress,raw,board,slots]
    intro a
    obtain ⟨p,hp,rfl⟩ := mem_image.mp a
    refine mem_image.mpr ⟨p,mem_sdiff.mpr ⟨(arm_mem f hp).1,?_⟩,rfl⟩
    intro bad
    obtain ⟨j,hj,hpj⟩ := mem_biUnion.mp bad
    exact (mem_sdiff.mp hi).2 ((arm_unique f hpj hp) ▸ hj)
  · simp [compress,board,slots,raw,loose]; exact fun he _ => he
  · simp [board,slots]

open scoped Classical
noncomputable def keysOf (J : Finset Label) (R : Label → RawRow) := J.image (compress ∘ R)
def usesSlot (k : Stamp) (x : Token) := x ∈ k.1

theorem compressed_branch (hf : Valid f) (h : Candidate15 f m) :
    (keysOf (rest f) (raw f m)).card = (rest f).card ∧
    Peels usesSlot (fun k => ∃ a, Generated (packed (allCherries f))
       (packed (extras f)) (outside f) ((allCherries f).card-30)
       ((full f).card-2) a ∧ compress a = k)
       (fun _ _ => True) (keysOf (rest f) (raw f m)) (board f) := by
  have pr := h.masks Stamp (compress ∘ raw f m) (fun k x => token x ∈ k.1)
    (fun i _ => token_correct hf m i)
  refine ⟨pr.1,peel_cover _ _ _ _ _ ?_ ?_ ?_ ?_⟩
  · intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact ⟨_,generated_rows hf h hi,rfl⟩
  · intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    obtain ⟨x,hx⟩ := h.nonempty_rows i hi
    exact ⟨token x,(token_correct hf m i x).mpr hx⟩
  · intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact fun _ hx => within_board m hi hx
  · intro z hz
    obtain ⟨x,rfl⟩ := token_onto z hz
    exact pr.2 x

end A403799
