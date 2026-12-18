import A403799Lean.Definitions
import Mathlib.Data.Finset.Max

/-! The same alternating-cycle argument classifies two point links
and the empty cells of a pair of parallel classes. -/
namespace A403799
open Finset
variable {X : Type} [DecidableEq X]

structure MatchingOn (S : Finset X) (a : X → X) : Prop where
  closed : ∀ x ∈ S, a x ∈ S
  inv : ∀ x ∈ S, a (a x) = x
  ne : ∀ x ∈ S, a x ≠ x

variable {S : Finset X} {a b : X → X}

/-- Each step appends a fresh a-edge via a b-edge. -/
inductive Chain (a b : X → X) (x : X) : X → Finset X → Prop
  | start (h : a x ≠ x) : Chain a b x (a x) {x,a x}
  | step {y U} (p : Chain a b x y U) (h : b y ∉ U)
      (g : a (b y) ∉ U) (ne : a (b y) ≠ b y) :
      Chain a b x (a (b y)) (insert (a (b y)) (insert (b y) U))

def RingOn (a b : X → X) (U : Finset X) :=
  ∃ x y, Chain a b x y U ∧ b y = x

lemma MatchingOn.remove {U : Finset X} (h : MatchingOn S a)
    (closed : ∀ v ∈ U, a v ∈ U) : MatchingOn (S \ U) a := by
  refine ⟨?_,fun v hv => h.inv v (mem_sdiff.mp hv).1,fun v hv => h.ne v (mem_sdiff.mp hv).1⟩
  intro v hv
  obtain ⟨s,u⟩ := mem_sdiff.mp hv
  exact mem_sdiff.mpr ⟨h.closed v s,fun e => u (by simpa [h.inv v s] using closed _ e)⟩

theorem extract_ring (ha : MatchingOn S a) (hb : MatchingOn S b)
    (diff : ∀ x ∈ S, a x ≠ b x) (non : S.Nonempty) :
    ∃ U ⊆ S, RingOn a b U ∧ 4 ≤ U.card ∧ U.card % 2 = 0 ∧
       MatchingOn (S \ U) a ∧ MatchingOn (S \ U) b := by
  obtain ⟨x,hx⟩ := non
  classical
  let paths := S.powerset.filter fun U =>
    ∃ y, Chain a b x y U ∧ x ∈ U ∧ y ∈ U ∧ U.card % 2 = 0 ∧
      (∀ z ∈ U, a z ∈ U) ∧ (∀ z ∈ U, z ≠ x → z ≠ y → b z ∈ U ∧ b z ≠ y) ∧
      (U.card = 2 → y = a x)
  have first : ({x,a x} : Finset X) ∈ paths := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (by intro z hz; simp at hz; rcases hz with h|h <;> rw [h]; exact hx; exact ha.closed x hx),
      a x,.start (ha.ne x hx),by simp,by simp,by simp [(ha.ne x hx).symm],?_,?_,fun _ => rfl⟩
    · intro z hz
      simp at hz
      rcases hz with h|h
      · simp [h]
      · simp [h,ha.inv x hx]
    · intro z hz
      simp at hz; tauto
  obtain ⟨U,hU,maximal⟩ := exists_max_image paths card ⟨_,first⟩
  obtain ⟨sub,y,path,xu,yu,even,ac,bc,small⟩ := mem_filter.mp hU
  have us := mem_powerset.mp sub
  have ys := us yu
  have back : b y = x := by
    by_contra bx
    have h : b y ∉ U := by
      intro hit
      exact (bc _ hit bx (hb.ne y ys)).2 (hb.inv _ ys)
    have bs := hb.closed y ys
    have g : a (b y) ∉ U := fun e => h (by simpa [ha.inv _ bs] using ac _ e)
    have ne := ha.ne _ bs
    let V := insert (a (b y)) (insert (b y) U)
    have sz : V.card = U.card + 2 := by simp [V,ne,g,h]
    have hv : V ∈ paths := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (by exact insert_subset (ha.closed _ bs) (insert_subset bs us)),
        _,.step path h g ne,by simp [V,xu],by simp [V],by omega,?_,?_,by
          have := card_pos.mpr (show U.Nonempty from ⟨_,xu⟩); omega⟩
      · intro z hz
        simp only [V,mem_insert] at hz ⊢
        rcases hz with rfl|rfl|hz
        · simp [ha.inv _ bs]
        · simp
        · exact Or.inr (Or.inr (ac _ hz))
      · intro z hz zx za
        simp only [V,mem_insert] at hz ⊢
        have neq : z ∈ U → b z ≠ a (b y) := by
          intro zz eq
          by_cases zy : z = y
          · exact ne (by rw [← eq,zy])
          exact g (eq ▸ (bc _ zz zx zy).1)
        rcases hz with rfl|rfl|hz
        · contradiction
        · simp [hb.inv y ys,yu,show y ≠ a (b y) from fun e => g (e ▸ yu)]
        · by_cases zy : z = y
          · simp [zy,ne.symm]
          · exact ⟨Or.inr (Or.inr (bc _ hz zx zy).1),neq hz⟩
    have := maximal V hv
    omega
  have rev : b x = y := by rw [← back,hb.inv _ ys]
  refine ⟨U,us,⟨x,y,path,back⟩,?_,even,ha.remove ac,hb.remove ?_⟩
  · have := card_pos.mpr (show U.Nonempty from ⟨_,xu⟩)
    have h : U.card ≠ 2 := fun e => diff x hx ((small e).symm.trans rev.symm)
    omega
  · intro z hz
    by_cases zx : z = x
    · rwa [zx,rev]
    by_cases zy : z = y
    · rwa [zy,back]
    exact (bc z hz zx zy).1

inductive Rings (a b : X → X) : Finset X → List ℕ → Prop
  | nil : Rings a b ∅ []
  | cons {S U L} (sub : U ⊆ S) (r : RingOn a b U) (tail : Rings a b (S \ U) L) :
      Rings a b S (U.card :: L)

theorem alternating_cycles (ha : MatchingOn S a) (hb : MatchingOn S b)
    (diff : ∀ x ∈ S, a x ≠ b x) :
    ∃ L, Rings a b S L ∧ L.sum = S.card ∧ ∀ d ∈ L, 4 ≤ d ∧ d%2 = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S; exact ⟨[],.nil,by simp,by simp⟩
    obtain ⟨U,sub,r,lo,ev,pa,pb⟩ := extract_ring ha hb diff h
    have size := card_sdiff_add_card_eq_card sub
    have lt : S \ U ⊂ S := ssubset_iff_of_subset sdiff_subset |>.mpr (by
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < U.card by omega)
      exact ⟨v,sub hv,fun e => (mem_sdiff.mp e).2 hv⟩)
    obtain ⟨L,p,sz,d⟩ := ih _ lt pa pb (fun x hx => diff _ (mem_sdiff.mp hx).1)
    exact ⟨_,.cons sub r p,by rw [List.sum_cons,sz]; omega,by simpa only [List.forall_mem_cons] using And.intro (And.intro lo ev) d⟩

def FourShapes (L : List ℕ) : Prop :=
  L = [12] ∨ L = [8,4] ∨ L = [4,8] ∨ L = [6,6] ∨ L = [4,4,4]

def TwoShapes (L : List ℕ) : Prop :=
  L = [10] ∨ L = [4,6] ∨ L = [6,4]

lemma cycle_shapes (L : List ℕ) (p : ∀ d ∈ L, 4 ≤ d ∧ d%2 = 0) :
    (L.sum = 12 → FourShapes L) ∧ (L.sum = 10 → TwoShapes L) := by
  unfold FourShapes TwoShapes
  rcases L with _|⟨a,_|⟨b,_|⟨c,_|⟨d,L⟩⟩⟩⟩ <;> simp at * <;> omega
end A403799
