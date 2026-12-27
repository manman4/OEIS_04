import A404152Lean.Cone

/-! Exact hyperplane intersection by zero rays and pairs of opposite signs. -/
namespace A404152Lean.Cone
variable {ι : Type} {R : Rays ι} {L : Row ι} {x y : Point ι}

def cross (L : Row ι) (u v : Point ι) : Point ι :=
  L u • v - L v • u

def cut (R : Rays ι) (L : Row ι) : Rays ι :=
  {w | (w ∈ R ∧ L w = 0) ∨
    ∃ u ∈ R, ∃ v ∈ R, 0 < L u ∧ L v < 0 ∧ w = cross L u v}

theorem cross_zero (L : Row ι) (x y : Point ι) : L (cross L x y) = 0 := by
  simp only [cross,map_sub,map_smul,smul_eq_mul]
  ring

theorem cross_hull (a : Hull R x) (b : Hull R y) (p : 0 < L x) (q : L y < 0) :
    Hull R (cross L x y) := by
  rw [cross,sub_eq_add_neg,← neg_smul]
  exact .add (.mul p.le b) (.mul (neg_nonneg.mpr q.le) a)

theorem cut_sound (h : Hull (cut R L) x) : Hull R x ∧ L x = 0 := by
  constructor
  · apply h.bind
    rintro z (⟨i,_⟩ | ⟨u,i,v,j,p,q,rfl⟩)
    · exact .ray i
    · exact cross_hull (.ray i) (.ray j) p q
  · apply h.vanish
    rintro z (⟨_,e⟩ | ⟨u,_,v,_,_,_,rfl⟩)
    · exact e
    · exact cross_zero _ _ _

private def leftMap (L : Row ι) (v : Point ι) : Point ι →ₗ[ℚ] Point ι where
  toFun u := cross L u v
  map_add' u w := by
    ext i
    simp only [cross,map_add,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  map_smul' a u := by
    ext i
    simp only [cross,map_smul,RingHom.id_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring

private def rightMap (L : Row ι) (u : Point ι) : Point ι →ₗ[ℚ] Point ι where
  toFun v := cross L u v
  map_add' v w := by
    ext i
    simp only [cross,map_add,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  map_smul' a v := by
    ext i
    simp only [cross,map_smul,RingHom.id_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring

def plus (R : Rays ι) (L : Row ι) : Rays ι := {z | z ∈ R ∧ 0 < L z}
def minus (R : Rays ι) (L : Row ι) : Rays ι := {z | z ∈ R ∧ L z < 0}

/-- Bilinearity expands the cross of two combinations into the required pairs. -/
theorem cross_combinations (u : Hull (plus R L) x) (v : Hull (minus R L) y) :
    Hull (cut R L) (cross L x y) := by
  apply u.map (leftMap L y)
  intro a i
  apply v.map (rightMap L a)
  intro b j
  exact .ray (Or.inr ⟨a,i.1,b,j.1,i.2,j.2,rfl⟩)

private theorem positive_or_zero (h : Hull R x) (p : ∀ u ∈ R, 0 < L u) :
    x = 0 ∨ 0 < L x := by
  induction h with
  | zero => exact Or.inl rfl
  | ray i => exact Or.inr (p _ i)
  | add _ _ a b =>
    rw [map_add]
    rcases a with rfl | a
    · simpa only [map_zero,zero_add] using b
    rcases b with rfl | b
    · right; simpa only [map_zero,add_zero] using a
    · exact Or.inr (add_pos a b)
  | @mul a u t _ ih =>
    rcases ih with rfl | i
    · exact Or.inl (smul_zero _)
    rcases t.eq_or_lt with e | pos
    · exact Or.inl (by rw [← e,zero_smul])
    · rw [map_smul]; exact Or.inr (mul_pos pos i)

private theorem decompose (L : Row ι) (h : Hull R x) :
    ∃ z u v, Hull (cut R L) z ∧ Hull (plus R L) u ∧ Hull (minus R L) v ∧
      x = z + (u + v) := by
  induction h with
  | zero => exact ⟨0,0,0,.zero,.zero,.zero,by simp⟩
  | @ray r i =>
    rcases lt_trichotomy (L r) 0 with t | t | t
    · exact ⟨0,0,r,.zero,.zero,.ray ⟨i,t⟩,by simp⟩
    · exact ⟨r,0,0,.ray (Or.inl ⟨i,t⟩),.zero,.zero,by simp⟩
    · exact ⟨0,r,0,.zero,.ray ⟨i,t⟩,.zero,by simp⟩
  | add _ _ a b =>
    obtain ⟨z,u,v,c,p,q,rfl⟩ := a
    obtain ⟨w,s,t,d,i,j,rfl⟩ := b
    exact ⟨z+w,u+s,v+t,c.add d,p.add i,q.add j,by ac_rfl⟩
  | @mul a r h _ ih =>
    obtain ⟨z,u,v,c,p,q,rfl⟩ := ih
    exact ⟨a • z,a • u,a • v,.mul h c,.mul h p,.mul h q,by simp only [smul_add]⟩

theorem cut_exact : Hull (cut R L) x ↔ Hull R x ∧ L x = 0 := by
  refine ⟨cut_sound,?_⟩
  rintro ⟨h,e⟩
  obtain ⟨z,u,v,c,p,q,rfl⟩ := decompose L h
  rw [map_add,(cut_sound c).2,zero_add,map_add] at e
  apply c.add
  rcases positive_or_zero (L := L) p (fun _ i => i.2) with rfl | pos
  · have hu : L v = 0 := by simpa using e
    rcases positive_or_zero (L := -L) q (fun _ i => by
      rw [LinearMap.neg_apply]; exact neg_pos.mpr i.2) with rfl | neg
    · rw [zero_add]; exact .zero
    · simp [hu] at neg
  · have eq : cross L u v = L u • (u+v) := by
      have hv : L v = -L u := by linarith
      rw [cross,hv,neg_smul,sub_neg_eq_add,smul_add,add_comm]
    have pair := cross_combinations p q
    rw [eq] at pair
    have r := Hull.mul (inv_nonneg.mpr pos.le) pair
    rwa [inv_smul_smul₀ pos.ne'] at r

theorem cut_regular (r : Regular R) (L : Row ι) : Regular (cut R L) := by
  refine ⟨fun _ i => (cut_sound (.ray i)).1.nn r.nonneg,?_⟩
  intro u v a b h
  exact cut_exact.mpr ⟨r.subtract (cut_sound a).1 (cut_sound b).1 h,
    by rw [map_sub,(cut_sound a).2,(cut_sound b).2,sub_zero]⟩

end A404152Lean.Cone
