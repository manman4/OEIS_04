import A403114Lean.GraphEightEncoding

namespace A403114

/-- Vertices selected by an eight-bit mask. -/
def maskSet8 (m : BitVec 8) : Finset (Fin 8) :=
  Finset.univ.filter (fun v => m.getLsbD v.val=true)

def activeEdge8 (m : BitVec 8) (e : Fin 28) : Bool :=
  m.getLsbD (edgeEnds8 e).1.val && m.getLsbD (edgeEnds8 e).2.val

/-- All selected potential edges are present, or all are absent. -/
def homogeneousMask8 (g : BitVec 28) (m : BitVec 8) : Bool :=
  (List.finRange 28).all (fun e => !activeEdge8 m e || g.getLsbD e.val) ||
  (List.finRange 28).all (fun e => !activeEdge8 m e || !g.getLsbD e.val)

theorem activeEdge8_of_mem (m : BitVec 8) {v w : Fin 8} (hne : v≠w)
    (hv : v ∈ maskSet8 m) (hw : w ∈ maskSet8 m) :
    activeEdge8 m ⟨edgeIndex8 v w,edgeIndex8_lt v w hne⟩=true := by
  have hv' : m.getLsbD v.val=true := (Finset.mem_filter.mp hv).2
  have hw' : m.getLsbD w.val=true := (Finset.mem_filter.mp hw).2
  rcases edgeEnds8_index v w hne with h | h <;>
    simp [activeEdge8,h,hv',hw']

/-- Soundness of the fast bit-mask test, in the original graph definition. -/
theorem homogeneousMask8_sound (g : BitVec 28) (m : BitVec 8)
    (h : homogeneousMask8 g m=true) :
    Homogeneous (graph8 g) (maskSet8 m : Set (Fin 8)) := by
  have h' : ((List.finRange 28).all (fun e => !activeEdge8 m e || g.getLsbD e.val)=true) ∨
      ((List.finRange 28).all (fun e => !activeEdge8 m e || !g.getLsbD e.val)=true) := by
    simpa only [homogeneousMask8,Bool.or_eq_true_iff] using h
  rcases h' with h | h
  · left
    intro v hv w hw hne
    let e : Fin 28 := ⟨edgeIndex8 v w,edgeIndex8_lt v w hne⟩
    have he := (List.all_eq_true.mp h) e (List.mem_finRange e)
    have ha : activeEdge8 m e=true := activeEdge8_of_mem m hne hv hw
    exact ⟨hne,by simpa [ha,e] using he⟩
  · right
    intro v hv w hw hne hadj
    let e : Fin 28 := ⟨edgeIndex8 v w,edgeIndex8_lt v w hne⟩
    have he := (List.all_eq_true.mp h) e (List.mem_finRange e)
    have ha : activeEdge8 m e=true := activeEdge8_of_mem m hne hv hw
    have hn : g.getLsbD (edgeIndex8 v w)=false := by simpa [ha,e] using he
    have hp := hadj.2
    rw [hn] at hp
    contradiction

abbrev MaskTriple8 := BitVec 8 × BitVec 8 × BitVec 8

def masks8 (p : MaskTriple8) : Fin 3 → BitVec 8 := ![p.1,p.2.1,p.2.2]

def unionMasks8 (p : MaskTriple8) : BitVec 8 := p.1 ||| p.2.1 ||| p.2.2

/-- Overlaps and empty parts are allowed by the cover-to-partition bridge. -/
def testCover8 (g : BitVec 28) (p : MaskTriple8) : Bool :=
  (unionMasks8 p == 255) && homogeneousMask8 g p.1 &&
    homogeneousMask8 g p.2.1 && homogeneousMask8 g p.2.2

theorem fullMask8 : ∀ v : Fin 8, (255 : BitVec 8).getLsbD v.val=true := by
  decide +kernel

theorem testCover8_sound (g : BitVec 28) (p : MaskTriple8)
    (h : testCover8 g p=true) : Colorable (graph8 g) 3 := by
  have ht : unionMasks8 p=255 ∧ homogeneousMask8 g p.1=true ∧
      homogeneousMask8 g p.2.1=true ∧ homogeneousMask8 g p.2.2=true := by
    simpa [testCover8,and_assoc] using h
  have hcov (v : Fin 8) : ∃ i : Fin 3, v ∈ maskSet8 (masks8 p i) := by
    have he := congrArg (fun m : BitVec 8 => m.getLsbD v.val) ht.1
    change (unionMasks8 p).getLsbD v.val=(255 : BitVec 8).getLsbD v.val at he
    simp only [unionMasks8,BitVec.getLsbD_or,fullMask8 v] at he
    rcases Bool.or_eq_true_iff.mp he with h01 | h2
    · rcases Bool.or_eq_true_iff.mp h01 with h0 | h1
      · exact ⟨0,by simp [maskSet8,masks8,h0]⟩
      · exact ⟨1,by simp [maskSet8,masks8,h1]⟩
    · exact ⟨2,by simp [maskSet8,masks8,h2]⟩
  have hh (i : Fin 3) : homogeneousB (graph8 g) (maskSet8 (masks8 p i))=true := by
    apply (homogeneousB_iff _ _).mpr
    fin_cases i
    · exact homogeneousMask8_sound g p.1 ht.2.1
    · exact homogeneousMask8_sound g p.2.1 ht.2.2.1
    · exact homogeneousMask8_sound g p.2.2 ht.2.2.2
  apply coverB_sound (graph8 g) (fun i => maskSet8 (masks8 p i))
  simpa only [coverB,decide_eq_true_eq] using (And.intro hcov hh)

end A403114
