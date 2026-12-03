import A403114Lean.Certificates

namespace A403114

/-- The 28 unordered potential edges of an eight-vertex simple graph. -/
def edgeEnds8 : Fin 28 → Fin 8 × Fin 8 := ![(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,3), (2,4), (2,5), (2,6), (2,7), (3,4), (3,5), (3,6), (3,7), (4,5), (4,6), (4,7), (5,6), (5,7), (6,7)]

def edgeIndex8 (v w : Fin 8) : ℕ :=
  let i := min v.val w.val
  let j := max v.val w.val
  i*(15-i)/2+(j-i-1)

theorem edgeIndex8_lt : ∀ v w : Fin 8, v≠w → edgeIndex8 v w < 28 := by
  decide +kernel

theorem edgeEnds8_index : ∀ v w : Fin 8, ∀ h : v≠w,
    edgeEnds8 ⟨edgeIndex8 v w,edgeIndex8_lt v w h⟩ = (v,w) ∨
    edgeEnds8 ⟨edgeIndex8 v w,edgeIndex8_lt v w h⟩ = (w,v) := by
  decide +kernel

def graph8 (g : BitVec 28) : SimpleGraph (Fin 8) where
  Adj v w := v≠w ∧ g.getLsbD (edgeIndex8 v w)=true
  symm v w h := ⟨Ne.symm h.1,by
    simpa only [edgeIndex8,Nat.min_comm,Nat.max_comm] using h.2⟩
  loopless v h := h.1 rfl

instance (g : BitVec 28) : DecidableRel (graph8 g).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- An encoding constructed from the graph's actual adjacency decisions. -/
def encodeGraph8 (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] : BitVec 28 :=
  BitVec.ofBoolListLE (List.ofFn (fun e : Fin 28 =>
    decide (G.Adj (edgeEnds8 e).1 (edgeEnds8 e).2)))

theorem encodeGraph8_get (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] (e : Fin 28) :
    (encodeGraph8 G).getLsbD e.val = decide (G.Adj (edgeEnds8 e).1 (edgeEnds8 e).2) := by
  unfold encodeGraph8
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  rw [dif_pos e.isLt]
  rfl

/-- Every graph on Fin 8 is represented; no graph-enumeration completeness
hypothesis is used by the finite Boolean proof. -/
theorem graph8_encode_adj (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (v w : Fin 8) : (graph8 (encodeGraph8 G)).Adj v w ↔ G.Adj v w := by
  by_cases hne : v=w
  · subst w
    simp [graph8]
  · let e : Fin 28 := ⟨edgeIndex8 v w,edgeIndex8_lt v w hne⟩
    have hb := encodeGraph8_get G e
    rcases edgeEnds8_index v w hne with he | he
    · simpa [graph8,e,he,hne] using congrArg (fun b : Bool => b=true) hb
    · simpa [graph8,e,he,hne,SimpleGraph.adj_comm] using congrArg (fun b : Bool => b=true) hb

end A403114
