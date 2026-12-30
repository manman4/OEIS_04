import A404254Lean.SideColors

namespace A404254Lean.Graph.Pages
open Finset
open scoped Classical
variable {G : Graph} {s I O : Vertices} {a b : ℕ} {x : ℕ → ℕ}
variable (p : G.Pages s a b I O)
include p

theorem forbidMono {u v w i : ℕ} (m : i ∈ I)
    (hu : u ∈ O) (hv : v ∈ O) (hw : w ∈ O)
    (uv : G.adj u v) (uw : G.adj u w) (vw : G.adj v w)
    (r : G.adj i u) (t : G.adj i v) (q : G.adj i w) : False :=
  p.noMono m ⟨u,mem_filter.mpr ⟨hu,r⟩,v,mem_filter.mpr ⟨hv,t⟩,w,mem_filter.mpr ⟨hw,q⟩,uv,uw,vw⟩

theorem ringGap (c : G.compl.CycleOrder O 6 x) {l r i j k : ℕ}
    (side : G.nbr O b = {x l,x r})
    (bounds : l ≤ 6 ∧ r ≤ 6 ∧ i ≤ 6 ∧ j ≤ 6 ∧ k ≤ 6)
    (off : i ≠ l ∧ i ≠ r ∧ j ≠ l ∧ j ≠ r ∧ k ≠ l ∧ k ≠ r)
    (path : (i+1 = j ∨ (i = 6 ∧ j = 0)) ∧ (j+1 = k ∨ (j = 6 ∧ k = 0))) :
    ∃ t ∈ I, G.adj t (x i) ∧ G.adj t (x k) := by
  obtain ⟨u,v,m,n,o⟩ := bounds
  apply p.gapColor (c.mem _ m) (c.mem _ n) (c.mem _ o)
  · rw [side]
    apply disjoint_left.mpr
    intro z e f
    simp only [mem_insert,mem_singleton] at e f
    have w : ∀ h ≤ 6, ∀ t ≤ 6, x h = x t → h = t := c.inj
    rcases e with rfl|rfl|rfl <;> rcases f with f|f <;>
      have := w _ (by omega) _ (by omega) f <;> omega
  · exact fun e => absurd (c.inj i m j n e) (by omega)
  · exact fun e => absurd (c.inj i m k o e) (by omega)
  · exact fun e => absurd (c.inj j n k o e) (by omega)
  · rw [c.original m n]; omega
  · rw [c.original n o]; omega

theorem no34 (c : G.compl.CycleOrder O 6 x) (h : G.hits O 5)
    (l : G.nbr O a = {x 0,x 1}) (r : G.nbr O b = {x 3,x 4}) : False := by
  obtain ⟨i,m,e,f⟩ := p.swapEnds.ringGap c (i:=2) (j:=3) (k:=4) l
    (by decide) (by decide) (by decide)
  obtain ⟨j,n,u,v⟩ := p.swapEnds.ringGap c (i:=4) (j:=5) (k:=6) l
    (by decide) (by decide) (by decide)
  have z := p.swapEnds.sideUnique h (v:=x 4) (by simp [r])
  obtain rfl := z.equal m f n u
  exact p.forbidMono m (c.mem 2 (by decide)) (c.mem 4 (by decide)) (c.mem 6 le_rfl)
    (by rw [c.original (by decide) (by decide)]; decide)
    (by rw [c.original (by decide) (by decide)]; decide)
    (by rw [c.original (by decide) (by decide)]; decide) e f v

end A404254Lean.Graph.Pages
