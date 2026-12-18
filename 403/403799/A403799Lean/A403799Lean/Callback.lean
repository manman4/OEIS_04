import A403799Lean.Tomita
import A403799Lean.Truncation

/-! Count the callback occurrences in enumerate_packings_tomita.
A fresh call reports its current selection once. Moving left in the
same colour order only continues the loop, without another callback. -/
namespace A403799.Count
open Finset Polynomial
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

/-- Output entries record only the additional vertices. The true state
is the start of a call and the false state is its remaining loop. -/
inductive Trace (lo hi : ℕ) : Bool → ℕ → Finset V → List (Finset V) → Prop
  | call {n S L} (loop : Trace lo hi false n S L) :
      Trace lo hi true n S (if lo ≤ n ∧ n ≤ hi then ∅ :: L else L)
  | stop {n S} (cut : hi ≤ n ∨ S = ∅ ∨ n + S.card < lo ∨
      ∃ r, Tomita.Prefix R S r ∧ n+r < lo) : Trace lo hi false n S []
  | split {n S v take skip} (hv : v ∈ S)
      (left : Trace lo hi true (n+1) ((S.erase v).filter (R v)) take)
      (right : Trace lo hi false n (S.erase v) skip) :
      Trace lo hi false n S (take.map (insert v) ++ skip)

def Wanted (lo hi : ℕ) (fresh : Bool) (n : ℕ) (S P : Finset V) :=
  P ⊆ S ∧ Set.Pairwise (↑P) R ∧ lo ≤ n + P.card ∧ n + P.card ≤ hi ∧
    (fresh = true ∨ P.Nonempty)

variable {R} {lo hi n : ℕ} {S : Finset V} {fresh : Bool} {L : List (Finset V)}

/-- The trace relation has a run for every finite pool. The uniqueness
proof below also permits earlier breaks justified by a colour bound. -/
theorem trace_exists (R : V → V → Prop) [DecidableRel R] (lo hi : ℕ)
    (S : Finset V) (n : ℕ) : ∃ L, Trace R lo hi true n S L := by
  suffices ∃ L, Trace R lo hi false n S L by
    obtain ⟨L,h⟩ := this
    exact ⟨_,.call h⟩
  induction S using Finset.strongInductionOn generalizing n with
  | _ S ih =>
    by_cases cut : hi ≤ n ∨ S = ∅ ∨ n + S.card < lo
    · exact ⟨[],.stop (by tauto)⟩
    obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr (show S ≠ ∅ by tauto)
    obtain ⟨_,right⟩ := ih _ (erase_ssubset hv) n
    obtain ⟨_,left⟩ := ih _ (Finset.ssubset_of_subset_of_ssubset
      (filter_subset (R v) (S.erase v)) (erase_ssubset hv)) (n+1)
    exact ⟨_,.split hv (.call left) right⟩

theorem trace_exact (sym : Symmetric R) (irr : Irreflexive R)
    (run : Trace R lo hi fresh n S L) :
    L.Nodup ∧ ∀ P, P ∈ L ↔ Wanted R lo hi fresh n S P := by
  induction run with
  | @call n S L _ ih =>
    have out : ∅ ∉ L := fun h => by simpa [Wanted] using (ih.2 ∅).mp h
    constructor
    · split
      · exact List.nodup_cons.mpr ⟨out,ih.1⟩
      · exact ih.1
    intro P
    rcases eq_empty_or_nonempty P with rfl|hp
    · split <;> simp_all [Wanted]
    · split <;> simp [ih.2,Wanted,hp,hp.ne_empty]
  | @stop n S cut =>
    refine ⟨List.nodup_nil,fun P => iff_of_false (List.not_mem_nil) ?_⟩
    rintro ⟨sub,pair,a,b,h⟩
    have pos := card_pos.mpr (h.resolve_left (by decide))
    have bound := card_le_card sub
    rcases cut with e|rfl|e|⟨r,p,c⟩
    · omega
    · rw [card_empty] at bound; omega
    · omega
    · have := Tomita.prefix_bound R sym irr p sub pair
      omega
  | @split n S v take skip hv _ _ lt rt =>
    have absent (P) (hp : P ∈ take) : v ∉ P := fun h =>
      (mem_erase.mp (mem_filter.mp (((lt.2 P).mp hp).1 h)).1).1 rfl
    constructor
    · apply List.nodup_append'.mpr
      refine ⟨lt.1.map_on ?_,rt.1,?_⟩
      · intro P hp Q hq e
        simpa [absent P hp,absent Q hq] using congrArg (fun s : Finset V => s.erase v) e
      · intro P hp hq
        obtain ⟨Q,_,rfl⟩ := List.mem_map.mp hp
        exact (mem_erase.mp (((rt.2 _).mp hq).1 (mem_insert_self ..))).1 rfl
    intro P
    rw [List.mem_append,List.mem_map,rt.2]
    constructor
    · rintro (⟨Q,hq,rfl⟩|⟨sub,pair,a,b,c⟩)
      · obtain ⟨sub,pair,a,b,_⟩ := (lt.2 Q).mp hq
        have size := card_insert_of_notMem (absent Q hq)
        refine ⟨insert_subset hv (sub.trans ((filter_subset _ _).trans (erase_subset _ _))),
          ?_,by omega,by omega,.inr ⟨v,mem_insert_self ..⟩⟩
        intro x hx y hy ne
        rcases mem_insert.mp hx with rfl|h <;> rcases mem_insert.mp hy with rfl|g
        · contradiction
        · exact (mem_filter.mp (sub g)).2
        · exact sym (mem_filter.mp (sub h)).2
        · exact pair h g ne
      · exact ⟨sub.trans (erase_subset _ _),pair,a,b,c⟩
    · rintro ⟨sub,pair,a,b,c⟩
      rcases split_packing R sub pair v with miss|⟨hit,inside⟩
      · exact .inr ⟨miss,pair,a,b,c⟩
      · refine .inl ⟨P.erase v,(lt.2 _).mpr ?_,insert_erase hit⟩
        have size := card_erase_of_mem hit
        have pos := card_pos.mpr (show P.Nonempty from ⟨v,hit⟩)
        exact ⟨inside,fun _ x _ y ne => pair (mem_erase.mp x).2 (mem_erase.mp y).2 ne,
          by omega,by omega,.inl rfl⟩

/-- The counter for B = 5*t + k equals coefficient k of the independently
evaluated conflict polynomial, including k = 0 when lo = 0. -/
theorem callback_count {T : Blocks 15} {out : List (Blocks 15)}
    {a : CoeffTable} {k : ℕ} (low : lo ≤ k) (high : k ≤ hi)
    (run : Trace joinable lo hi true 0 T out)
    (e : Evaluates hi (poly conflict (X : ℕ[X]) T) a) :
    (out.filter (fun P => decide (P.card = k))).length = a k := by
  have sym : Symmetric joinable := fun _ _ h =>
    ⟨Ne.symm h.1,by simpa [Compatible,inter_comm] using h.2⟩
  obtain ⟨nd,mem⟩ := trace_exact sym (fun _ h => h.1 rfl) run
  rw [← List.toFinset_card_of_nodup (nd.filter _),truncated_packings T e high]
  apply congrArg Finset.card
  ext P
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem,mem_filter,packing_iff]
  apply and_congr_left
  intro sz
  simp only [Wanted,sz,zero_add,low,high,true_or,and_true]
  exact and_congr_right (fun _ => ⟨fun h _ x _ y ne => (h x y ne).2,
    fun h _ x _ y ne => ⟨ne,h x y ne⟩⟩)

end A403799.Count
