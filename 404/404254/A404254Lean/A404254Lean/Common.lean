import A404254Lean.Fourteen
import A404254Lean.Pentagon

/-! In a triangle-free 13-vertex graph of independence number at
most four, every two-edge path extends to a pentagon. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {T G : Graph} {s : Vertices} {x y z v : ℕ}

theorem path_union (t : ¬T.tri s) (a : T.alphaLE s 4) (n : s.card = 13)
    (hx : x ∈ s) (hz : z ∈ s) (xz : x ≠ z) (m : ¬T.adj x z) :
    6 ≤ (T.nbr s x ∪ T.nbr s z).card := by
  by_contra! b
  let A := T.nbr s x ∪ T.nbr s z
  let W := s \ (A ∪ {x,z})
  have l := card_union_le A ({x,z} : Vertices)
  have sw : A ∪ {x,z} ⊆ s := union_subset (union_subset (nbr_subset ..) (nbr_subset ..))
    (by simp [insert_subset_iff,hx,hz])
  have w : 6 ≤ W.card := by
    unfold W
    rw [card_sdiff_of_subset sw]
    rw [show ({x,z} : Vertices).card = 2 by simp [xz]] at l
    change A.card < 6 at b
    omega
  have na : ¬ T.alphaLE W 2 := by
    intro f
    have := tri_free_bound_two (s:=W) (fun e => t (tri_mono sdiff_subset e)) f
    omega
  obtain ⟨u,hu,cu,i⟩ := not_not.mp (mt alpha_iff.mpr na)
  have out {j} (hj : j ∈ u) : j ≠ x ∧ j ≠ z ∧ ¬T.adj x j ∧ ¬T.adj z j := by
    obtain ⟨js,r⟩ := mem_sdiff.mp (hu hj)
    simp [A,nbr,js] at r
    tauto
  have j : T.indep (insert x (insert z u)) := by
    apply indep_insert (indep_insert i (fun _ e => (out e).2.2.2))
    intro p hp
    rcases mem_insert.mp hp with rfl|e
    · exact m
    · exact (out e).2.2.1
  have ub := a _ (insert_subset hx (insert_subset hz (Subset.trans hu sdiff_subset))) j
  have nox : x ∉ insert z u := fun h => (mem_insert.mp h).elim xz (fun h' => (out h').1 rfl)
  have noz : z ∉ u := fun h => (out h).2.1 rfl
  rw [card_insert_of_notMem nox,card_insert_of_notMem noz,cu] at ub
  contradiction

theorem path_extension (t : ¬T.tri s) (a : T.alphaLE s 4) (n : s.card = 13)
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (xy : T.adj x y) (yz : T.adj y z) (xz : x ≠ z) :
    ∃ p ∈ s, ∃ q ∈ s, T.adj z p ∧ T.adj p q ∧ T.adj q x ∧
      p ≠ x ∧ p ≠ y ∧ q ≠ y ∧ q ≠ z := by
  have m : ¬T.adj x z := fun e => t ⟨x,hx,y,hy,z,hz,xy,e,yz⟩
  have b := path_union t a n hx hz xz m
  have c : ∃ p ∈ T.nbr s z, ∃ q ∈ T.nbr s x, T.adj p q := by
    by_contra! no
    have h := a _ (union_subset (T.nbr_subset s x) (T.nbr_subset s z)) (by
      intro p hp q hq e
      rcases mem_union.mp hp with u|u <;> rcases mem_union.mp hq with w|w
      · exact indep_nbr t hx u w e
      · exact no _ w _ u (T.symm e)
      · exact no _ u _ w e
      · exact indep_nbr t hz u w e)
    omega
  obtain ⟨p,hp,q,hq,pq⟩ := c
  obtain ⟨ps,zp⟩ := mem_filter.mp hp
  obtain ⟨qs,xq⟩ := mem_filter.mp hq
  refine ⟨p,ps,q,qs,zp,pq,T.symm xq,?_,?_,?_,?_⟩
  · rintro rfl; exact m (T.symm zp)
  · rintro rfl; exact t ⟨x,hx,p,ps,q,qs,xy,xq,pq⟩
  · rintro rfl; exact t ⟨z,hz,p,ps,q,qs,zp,T.symm yz,pq⟩
  · rintro rfl; exact m xq

theorem no_extra_triangle {u : Vertices} (f : ¬G.tri u) (out : v ∉ u)
    (i : G.indep (G.nbr u v)) : ¬ G.tri (insert v u) := by
  intro e
  have h : G.hits (insert v u) (u.card+1) := by
    intro w hw cw
    rw [eq_of_subset_of_card_le hw (by rw [card_insert_of_notMem out,cw])]
    exact e
  exact f (covered (mem_insert_self ..) h (subset_insert ..) out i u (Subset.refl _) rfl)

theorem no_path_in_link (hf : G.free s 5) (h : G.hits s 6) (n : s.card = 14)
    (hv : v ∈ s) (t : ¬G.compl.tri (s.erase v))
    (hx : x ∈ G.compl.nbr s v) (hy : y ∈ G.compl.nbr s v) (hz : z ∈ G.compl.nbr s v)
    (xy : G.compl.adj x y) (yz : G.compl.adj y z) : x = z := by
  by_contra xz
  have link {i} (m : i ∈ G.compl.nbr s v) : i ∈ s.erase v :=
    mem_erase.mpr ⟨(ne (mem_filter.mp m).2).symm,(mem_filter.mp m).1⟩
  obtain ⟨p,hp,q,hq,zp,pq,qx,px,py,qy,qz⟩ :=
    path_extension t (alpha_sub (erase_subset ..) (compl_alpha hf)) (by rw [card_erase_of_mem hv,n])
      (link hx) (link hy) (link hz) xy yz xz
  let u : Vertices := {x,y,z,p,q}
  have su : u ⊆ s.erase v := by
    simp [u,insert_subset_iff,link hx,link hy,link hz,hp,hq]
  have vo : v ∉ u := fun a => notMem_erase _ _ (su a)
  have i : G.indep (G.nbr u v) := by
    apply indep_sub _ (indep_pair pq.2)
    intro j hj
    obtain ⟨ju,e⟩ := mem_filter.mp hj
    simp only [u,mem_insert,mem_singleton] at ju
    rcases ju with rfl|rfl|rfl|a|a
    · exact absurd e (mem_filter.mp hx).2.2
    · exact absurd e (mem_filter.mp hy).2.2
    · exact absurd e (mem_filter.mp hz).2.2
    · simp [a]
    · simp [a]
  have cu : u.card = 5 := by
    simp [u,ne xy,ne yz,ne zp,ne pq,px.symm,py.symm,qy.symm,qz.symm,xz,(ne qx).symm]
  exact no_extra_triangle (pentagon_no_tri xy yz zp pq qx) vo i
    (h _ (insert_subset hv (Subset.trans su (erase_subset ..))) (by rw [card_insert_of_notMem vo,cu]))

end A404254Lean.Graph
