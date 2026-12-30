import A404254Lean.Strand

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G T : Graph} {s V W A B : Vertices} {a b x y z : ℕ}

namespace Strand

theorem unstep (p : Strand T W a b) (l : 2 ≤ W.card) :
    ∃ s ⊆ W, ∃ i, T.adj a i ∧ Strand T s i b ∧ s.card + 1 = W.card ∧ a ∉ s := by
  cases p with
  | single => simp at l
  | step m e q =>
    exact ⟨_,subset_insert ..,_,e,q,(card_insert_of_notMem m).symm,m⟩

theorem shortTip (p : Strand T W a b) (l : W.card = 1) : a = b := by
  obtain ⟨i,r⟩ := card_eq_one.mp l
  have hm := p.tips
  rw [r,mem_singleton,mem_singleton] at hm
  exact hm.1.trans hm.2.symm

theorem oddLength (p : Strand G.compl W a b) (sub : W ⊆ V)
    (t : ¬G.compl.tri V) (h : G.hits V 5)
    (e : G.compl.adj a b) (o : W.card % 2 ≠ 0) : 7 ≤ W.card := by
  have d : W.card ≠ 1 := fun q => e.1 (p.shortTip q)
  by_contra! lt
  obtain ⟨s₁,r₁,i,f,q,c₁,_⟩ := p.unstep (by omega)
  obtain ⟨s₂,r₂,j,g,r,c₂,_⟩ := q.unstep (by omega)
  have sub₁ := Subset.trans r₁ sub
  have sub₂ := Subset.trans r₂ sub₁
  have ma := sub p.tips.1
  have mi := sub₁ q.tips.1
  have mj := sub₂ r.tips.1
  by_cases d' : s₂.card = 1
  · exact t ⟨a,ma,i,mi,j,mj,f,(r.shortTip d').symm ▸ e,g⟩
  obtain ⟨s₃,r₃,k,l,w,c₃,_⟩ := r.unstep (by omega)
  obtain ⟨s₄,r₄,m,n,z',c₄,_⟩ := w.unstep (by omega)
  have sub₃ := Subset.trans r₃ sub₂
  have mk := sub₃ w.tips.1
  have eq : m = b := z'.shortTip (by omega)
  subst m
  exact no_pentagon t h ma mi mj mk (sub p.tips.2) f g l n (G.compl.symm e)

end Strand
end A404254Lean.Graph
