import A403799Lean.Fork

/-! Agreement of the two counter updates for every choice of endpoint order. -/
namespace A403799
open Finset
open scoped Classical
variable {P D : Blocks 15} {t : Lookup15} {v w z a b c d : Pt15}

lemma straight_hit (h : ThirdTable P t) (f : Fork P D z a b c d)
    (x : t a c = w) (y : t b d = w) (mem : v ∈ insert w (D.biUnion id)) :
    Increment P v (D,w) := by
  have L := triple_ne (h.size _ f.left)
  have R := triple_ne (h.size _ f.right)
  have u := (h.lookup a c f.ac _).mpr x
  have r := (h.lookup b d f.bd _).mpr y
  have zw : z ≠ w := by
    rintro rfl
    have e : ({a,z,c} : Finset Pt15) ∈ P := by rw [pair_comm z c]; exact u
    have e' : ({a,z,b} : Finset Pt15) ∈ P := by rw [insert_comm a z]; exact f.left
    exact f.bc (((h.lookup a z L.1.symm _).mp e').symm.trans ((h.lookup a z L.1.symm _).mp e))
  refine ⟨z,a,b,c,d,f.pair,f.left,f.right,u,r,?_,?_⟩
  · obtain ⟨za,zb,ab⟩ := L
    obtain ⟨zc,zd,cd⟩ := R
    obtain ⟨_,aw,cw⟩ := triple_ne (h.size _ u)
    obtain ⟨_,bw,dw⟩ := triple_ne (h.size _ r)
    change ({z,a,b,c,d,w} : Finset Pt15).card = 6
    simp [card_insert_of_notMem,za,zb,zc,zd,zw,ab,f.ac,f.ad,aw,f.bc,f.bd,bw,cd,cw,dw]
  · rw [f.pair] at mem
    change v ∈ ({z,a,b,c,d,w} : Finset Pt15)
    simp only [mem_biUnion,mem_insert,mem_singleton,id_eq,exists_eq_left,or_and_right,exists_or] at mem ⊢
    clear * - mem
    tauto

theorem crossing_iff (h : ThirdTable P t) (f : Fork P D z a b c d) :
    Increment P v (D,w) ↔ v ∈ insert w (D.biUnion id) ∧
      ((t a c = w ∧ t b d = w) ∨ (t a d = w ∧ t b c = w)) := by
  constructor
  · intro m
    refine ⟨(event_data h m).2.2,?_⟩
    have L := triple_ne (h.size _ f.left)
    have u (x : Pt15) (hx : x ∈ ({z,a,b} : Finset Pt15)) (xz : x ≠ z)
        (xc : x ≠ c) (xd : x ≠ d) : t x c = w ∨ t x d = w := by
      obtain ⟨i,hi,ne,e⟩ := partner h m f.pair hx (by simp [xz,xc,xd])
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · exact (ne (by simp)).elim
      · exact .inl e
      · exact .inr e
    have neq (i : Pt15) (ai : a ≠ i) (bi : b ≠ i) : t a i ≠ t b i := by
      rw [lookup_swap h ai,lookup_swap h bi]
      exact distinct_crossings t (lookup_undo h) ai.symm bi.symm L.2.2
    rcases u a (by simp) L.1.symm f.ac f.ad with i|i <;>
      rcases u b (by simp) L.2.1.symm f.bc f.bd with j|j
    · exact (neq c f.ac f.bc (i.trans j.symm)).elim
    · exact .inl ⟨i,j⟩
    · exact .inr ⟨i,j⟩
    · exact (neq d f.ad f.bd (i.trans j.symm)).elim
  · rintro ⟨mem,⟨x,y⟩|⟨x,y⟩⟩
    · exact straight_hit h f x y mem
    · exact straight_hit h (fork_swap f) x y mem

noncomputable def pairHits (P D : Blocks 15) (v : Pt15) :=
  ((increments P v).filter fun e => e.1 = D).card

def bump (D : Blocks 15) (v i j : Pt15) :=
  if i = j ∧ v ∈ insert i (D.biUnion id) then 1 else 0

theorem two_updates (h : ThirdTable P t) (f : Fork P D z a b c d) (v : Pt15) :
    pairHits P D v = bump D v (t a c) (t b d) + bump D v (t a d) (t b c) := by
  let hit (i j : Pt15) : Finset (Blocks 15 × Pt15) :=
    if i = j ∧ v ∈ insert i (D.biUnion id) then {(D,i)} else ∅
  have mem (i j w : Pt15) : (D,w) ∈ hit i j ↔ v ∈ insert w (D.biUnion id) ∧ i = w ∧ j = w := by
    unfold hit
    split <;> simp only [mem_singleton,Prod.mk.injEq,notMem_empty] <;> grind
  have dis : Disjoint (hit (t a c) (t b d)) (hit (t a d) (t b c)) := by
    have ne := distinct_crossings t (lookup_undo h) f.ac f.ad (triple_ne (h.size _ f.right)).2.2
    unfold hit
    split_ifs <;> simp [ne]
  have eq : ((increments P v).filter fun e => e.1 = D) =
      hit (t a c) (t b d) ∪ hit (t a d) (t b c) := by
    ext ⟨B,w⟩
    by_cases e : B = D
    · subst B
      simp only [mem_filter,mem_increments,and_true,mem_union,mem,crossing_iff h f,and_or_left]
    · unfold hit
      split_ifs <;> simp [e]
  have sz (i j) : (hit i j).card = bump D v i j := by simp [hit,bump]; split <;> simp
  rw [pairHits,eq,card_union_of_disjoint dis,sz,sz]

end A403799
