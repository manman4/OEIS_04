import A404254Lean.StartRun
import A404254Lean.IsoSearch

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

def hasCompletion (J : Graph) (H : Vertices) : Prop :=
  ∃ (G : Graph) (t : Vertices) (v : ℕ), t.card = 18 ∧ v ∈ t ∧
    G.fit t (G.nbr t v).card ∧ iso G J (G.nbr t v) H

theorem root_criterion (J : Graph) (hz : z ∉ H) (c : H.card ≤ 17) :
    J.rootRun H z ↔ J.hasCompletion H := by
  constructor
  · intro a
    let B := J.attach z H
    have m : z ∈ insert z H := mem_insert_self ..
    have h : ∀ X ∈ B.initialList H z, B.ready (insert z H) z H.card X :=
      fun X k => (initial_mem.mp k).2.1
    obtain ⟨G,t,b,l,r,f,q⟩ := run_sound (H:=H) (k:=17-H.card) m h a
    have e : B.nbr (insert z H) z = H := by
      rw [center_nbr_off B H (B.loop z),attach_nbr hz (Subset.refl _)]
    rw [e] at q
    rw [card_insert_of_notMem hz] at l
    refine ⟨G,t,z,by omega,b m,?_,?_⟩
    · rwa [q]
    · rw [q]
      have p := r.sub (subset_insert z H)
      have j := attach_old hz H J
      exact iso_symm (iso_trans (show iso J B H H from ⟨id,j,image_id⟩) ⟨id,p,image_id⟩)
  · rintro ⟨G,t,v,n,m,a,f,q,rfl⟩
    exact root_complete n m a q hz

theorem center_slots (d n : ℕ) (l : d ≤ n) (b : n < 17) :
    slot (insert 17 (range n)) = n ∧
    insert n (insert 17 (range n)) = insert 17 (range (n+1)) ∧
    range d ⊆ range n := by
  have p : 17 ∉ range n := by simp; omega
  refine ⟨?_,by rw [insert_comm,range_add_one],range_mono l⟩
  simp [slot,card_insert_of_notMem p,b.ne]

theorem root_equiv {J : Graph} {U : Vertices} (r : iso G J H U)
    (a : z ∉ H) (b : x ∉ U) (c : H.card ≤ 17) (d : U.card ≤ 17) :
    G.rootRun H z ↔ J.rootRun U x := by
  rw [root_criterion G a c,root_criterion J b d]
  constructor
  · rintro ⟨A,t,v,n,h,m,e⟩
    exact ⟨A,t,v,n,h,m,iso_trans e r⟩
  · rintro ⟨A,t,v,n,h,m,e⟩
    exact ⟨A,t,v,n,h,m,iso_trans e (iso_symm r)⟩

end A404254Lean.Graph
