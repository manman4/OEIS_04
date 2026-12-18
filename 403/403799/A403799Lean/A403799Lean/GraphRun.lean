import A403799Lean.Callback

/-! A recursive certificate for count_packings_indep_poly. Only the
empty graph, cliques and the one-step constants load coefficients.
Components can be split off in any order and a memo hit reuses the
same derivation. -/
namespace A403799.Count
open Finset Polynomial
variable {V : Type} [DecidableEq V] (E : V → V → Prop) [DecidableRel E]

def loadPoly (K : ℕ) (p : ℕ[X]) := crop K p.coeff
def times (K : ℕ) (a b : CoeffTable) := crop K (convolution a b)
noncomputable def shifted (K : ℕ) (a b : CoeffTable) :=
  crop K (fun i => a i + times K (loadPoly K X) b i)

noncomputable def pathTable (K : ℕ) : ℕ → CoeffTable
  | 0 => loadPoly K 1
  | 1 => loadPoly K (1 + X)
  | n+2 => shifted K (pathTable K (n+1)) (pathTable K n)

lemma eval_shift {K p q a b} (ha : Evaluates K p a) (hb : Evaluates K q b) :
    Evaluates K (p + X*q) (shifted K a b) :=
  .add ha (.mul (.input X) hb)

/-- The polynomial shift is precisely a coefficient update, even at cutoff zero. -/
theorem shift_entries {K p q a b} (ha : Evaluates K p a) (hb : Evaluates K q b) :
    shifted K a b 0 = a 0 ∧
    ∀ i, i+1 ≤ K → shifted K a b (i+1) = a (i+1) + b i := by
  constructor
  · rw [low_coeff (eval_shift ha hb) 0 (Nat.zero_le _),low_coeff ha 0 (Nat.zero_le _)]
    simp
  · intro i hi
    rw [low_coeff (eval_shift ha hb) _ hi,low_coeff ha _ hi,
      low_coeff hb i (by omega),coeff_add,coeff_X_mul]

lemma eval_path (K n : ℕ) : Evaluates K (path X n) (pathTable K n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact .input 1
  | one => exact .input (1+X)
  | more n h g => exact eval_shift g h

/-- A split may separate any two nonempty unions of components.
Deletion permits any pivot, in particular a maximum-degree vertex. -/
inductive GraphRun (K : ℕ) : Finset V → CoeffTable → Prop
  | nil : GraphRun K ∅ (loadPoly K 1)
  | split {S T a b} (dis : Disjoint S T) (apart : ∀ x ∈ S, ∀ y ∈ T, ¬ E x y)
      (l : GraphRun K S a) (r : GraphRun K T b) : GraphRun K (S ∪ T) (times K a b)
  | clique {S} (full : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → E x y) :
      GraphRun K S (loadPoly K (1 + S.card • X))
  | chain {S} (con : Connected E S) (bd : ∀ u ∈ S, (nbr E S u).card ≤ 2)
      (v) (hv : v ∈ S) (leaf : (nbr E S v).card ≤ 1) :
      GraphRun K S (pathTable K S.card)
  | cycle {S} (con : Connected E S) (non : S.Nonempty)
      (reg : ∀ u ∈ S, (nbr E S u).card = 2) :
      GraphRun K S (shifted K (pathTable K (S.card-1)) (pathTable K (S.card-3)))
  | drop {S v a b} (hv : v ∈ S) (l : GraphRun K (S.erase v) a)
      (r : GraphRun K (rest E S v) b) : GraphRun K S (shifted K a b)

theorem eval_run (sym : Symmetric E) (irr : Irreflexive E) {K S a}
    (run : GraphRun E K S a) : Evaluates K (poly E X S) a := by
  induction run with
  | nil => rw [empty]; exact .input _
  | split dis apart _ _ l r => rw [factor E X sym dis apart]; exact .mul l r
  | clique full => rw [complete E X irr _ full]; exact .input _
  | chain con bd v hv lo =>
    rw [(path_value E X sym irr con bd v hv lo).1]
    exact eval_path _ _
  | cycle con non reg =>
    rw [cycle_value E X sym irr con non reg]
    exact eval_shift (eval_path _ _) (eval_path _ _)
  | drop hv _ _ l r => rw [deletion E X sym irr hv]; exact eval_shift l r

/-- Alternative decompositions and a cached evaluation agree on all requested entries. -/
theorem runs_agree (sym : Symmetric E) (irr : Irreflexive E) {K S a b}
    (left : GraphRun E K S a) (right : GraphRun E K S b) (i : ℕ) (hi : i ≤ K) :
    a i = b i := by
  rw [low_coeff (eval_run E sym irr left) i hi,low_coeff (eval_run E sym irr right) i hi]

lemma full_degree (irr : Irreflexive E) {S : Finset V}
    (deg : ∀ x ∈ S, S.card - 1 ≤ (nbr E S x).card) :
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → E x y := by
  intro x hx y hy ne
  have sub : nbr E S x ⊆ S.erase x := by
    intro z hz
    obtain ⟨m,h⟩ := mem_filter.mp hz
    exact mem_erase.mpr ⟨fun e => irr x (e ▸ h),m⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem hx]; exact deg x hx)
  exact (mem_filter.mp (show y ∈ nbr E S x by rw [eq]; exact mem_erase.mpr ⟨ne.symm,hy⟩)).2

/-- Every singleton cut has a crossing edge, including for a two-vertex component. -/
lemma connected_degree_pos {S : Finset V} (con : Connected E S) (size : 2 ≤ S.card)
    (v : V) (hv : v ∈ S) : 1 ≤ (nbr E S v).card := by
  have ne : (S \ {v}).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset (singleton_subset_iff.mpr hv),card_singleton]
    omega
  obtain ⟨x,hx,y,hy,e⟩ := con {v} (singleton_subset_iff.mpr hv) (singleton_nonempty _) ne
  rw [mem_singleton] at hx
  subst x
  exact card_pos.mpr ⟨y,mem_filter.mpr ⟨(mem_sdiff.mp hy).1,e⟩⟩

lemma connected_pair_complete (irr : Irreflexive E) {S : Finset V}
    (con : Connected E S) (two : S.card = 2) :
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → E x y := by
  apply full_degree E irr
  intro x hx
  rw [two]
  exact connected_degree_pos E con two.ge x hx

/-- The cycle branch tests the minimum, not the degree of every vertex. -/
lemma regular_of_min_ne_one {S : Finset V} (con : Connected E S) (size : 2 ≤ S.card)
    (bd : ∀ u ∈ S, (nbr E S u).card ≤ 2) {v : V} (hv : v ∈ S)
    (least : ∀ u ∈ S, (nbr E S v).card ≤ (nbr E S u).card)
    (ne : (nbr E S v).card ≠ 1) :
    ∀ u ∈ S, (nbr E S u).card = 2 := by
  intro u hu
  have := connected_degree_pos E con size v hv
  have := least u hu
  have := bd u hu
  omega

/-- Exhaustive branch selection with the same priority as the solver. -/
theorem run_exists (irr : Irreflexive E) (K : ℕ) (S : Finset V) :
    ∃ a, GraphRun E K S a := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with rfl|non
    · exact ⟨_,.nil⟩
    by_cases con : Connected E S
    · by_cases two : S.card = 2
      · exact ⟨_,.clique (connected_pair_complete E irr con two)⟩
      by_cases all : ∀ x ∈ S, S.card - 1 ≤ (nbr E S x).card
      · exact ⟨_,.clique (full_degree E irr all)⟩
      by_cases bd : ∀ x ∈ S, (nbr E S x).card ≤ 2
      · have size : 2 ≤ S.card := by
          by_contra! h
          exact all (fun x _ => by omega)
        obtain ⟨v,hv,least⟩ := exists_min_image S (fun v => (nbr E S v).card) non
        by_cases leaf : (nbr E S v).card = 1
        · exact ⟨_,.chain con bd v hv leaf.le⟩
        exact ⟨_,.cycle con non (regular_of_min_ne_one E con size bd hv least leaf)⟩
      obtain ⟨v,hv,_⟩ := exists_max_image S (fun v => (nbr E S v).card) non
      obtain ⟨a,l⟩ := ih _ (erase_ssubset hv)
      obtain ⟨b,r⟩ := ih _ (Finset.ssubset_of_subset_of_ssubset
        (filter_subset (fun x => ¬ E v x) (S.erase v)) (erase_ssubset hv))
      exact ⟨_,.drop hv l r⟩
    unfold Connected at con
    push Not at con
    obtain ⟨A,sub,⟨x,hx⟩,⟨y,hy⟩,apart⟩ := con
    obtain ⟨a,l⟩ := ih A ⟨sub,fun rev => (mem_sdiff.mp hy).2 (rev (mem_sdiff.mp hy).1)⟩
    obtain ⟨b,r⟩ := ih (S \ A) ⟨sdiff_subset,fun rev => (mem_sdiff.mp (rev (sub hx))).2 hx⟩
    have h := GraphRun.split (disjoint_sdiff_self_left.symm : Disjoint A (S \ A)) apart l r
    rw [union_sdiff_of_subset sub] at h
    exact ⟨_,h⟩

theorem verify_counts {T : Blocks 15} {out : List (Blocks 15)}
    {a : CoeffTable} {lo hi k : ℕ} (low : lo ≤ k) (high : k ≤ hi)
    (run : Trace joinable lo hi true 0 T out) (result : GraphRun conflict hi T a) :
    (out.filter (fun P => decide (P.card = k))).length = a k :=
  callback_count low high run (eval_run conflict conflict_sym conflict_irr result)

end A403799.Count
