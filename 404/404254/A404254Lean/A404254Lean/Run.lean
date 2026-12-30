import A404254Lean.StateMap

namespace A404254Lean.Graph
open Finset
open scoped Classical
variable {G : Graph} {s t u H M : Vertices} {v x y z k d : ℕ}

noncomputable section
/-- The centre is already present. For the consecutive C++ labels the next
point has index |s|-1. For arbitrary labels use a fresh point instead. -/
def slot (s : Vertices) :=
  if s.card - 1 ∈ s then s.sup id + 1 else s.card - 1

theorem slot_free (s : Vertices) : slot s ∉ s := by
  unfold slot
  split
  · intro h
    have e : s.sup id + 1 ≤ s.sup id := le_sup (f:=id) h
    omega
  · assumption

def ready (G : Graph) (s : Vertices) (v d : ℕ) (X : Vertices) :=
  X ⊆ s ∧ v ∉ X ∧ (G.attach (slot s) X).fit (insert (slot s) s) d

def nextList (G : Graph) (s H : Vertices) (v d k : ℕ) (X : Vertices) (L : List Vertices) :=
  optionsAfter (slot s) L (fun Y => decide
    (weight H X * k + weight H Y ≤ G.supply s H d ∧
    (G.attach (slot s) X).ready (insert (slot s) s) v d Y))

def run (H : Vertices) (v d : ℕ) : ℕ → Graph → Vertices → List Vertices → Prop
  | 0,G,s,_ => G.fit s d
  | 1,_,_,L => L ≠ []
  | k+2,G,s,L => ∃ pre X tail, L = pre ++ X :: tail ∧
      weight H X * (k+2) ≤ G.supply s H d ∧
      run H v d (k+1) (G.attach (slot s) X) (insert (slot s) s)
        (G.nextList s H v d (k+1) X (X :: tail))

theorem next_ready {X Y : Vertices} {L : List Vertices}
    (m : Y ∈ G.nextList s H v d k X L) :
    (G.attach (slot s) X).ready (insert (slot s) s) v d Y :=
  (of_decide_eq_true (option_iff.mp m).2).2

theorem next_ordered {X : Vertices} {L : List Vertices} (h : H ⊆ s) (a : ordered H L)
    (G : Graph) (v d k : ℕ) :
    ordered H (G.nextList s H v d k X L) :=
  option_order a (fun b => slot_free s (h b)) _

theorem empty_run (H : Vertices) (v d k : ℕ) (G : Graph) (s : Vertices) :
    ¬run H v d (k+1) G s [] := by
  cases k <;> simp [run]

theorem slot_nbr (hv : v ∈ s) {X : Vertices} (sub : X ⊆ s) (b : v ∉ X) (G : Graph) :
    (G.attach (slot s) X).nbr (insert (slot s) s) v = G.nbr s v := by
  have r := attach_old (slot_free s) X G
  have q := r.neighbours hv
  simp only [image_id,id_eq] at q
  rw [center_nbr_off _ _ (fun a => b ((attach_row (fun e => slot_free s (sub e)) G v).2.mp a)),q]

def endpoint (G : Graph) (s : Vertices) (v d k : ℕ) :=
  ∃ (J : Graph) (t : Vertices), s ⊆ t ∧ t.card = s.card + k ∧
    Relabel G J s id ∧ J.fit t d ∧ J.nbr t v = G.nbr s v

theorem endpoint_step {X : Vertices} (hv : v ∈ s) (r : G.ready s v d X)
    (b : (G.attach (slot s) X).endpoint (insert (slot s) s) v d k) :
    G.endpoint s v d (k+1) := by
  obtain ⟨J,t,u,c,f,m,n⟩ := b
  rw [card_insert_of_notMem (slot_free s)] at c
  rw [slot_nbr hv r.1 r.2.1] at n
  have a := attach_old (slot_free s) X G
  refine ⟨J,t,Subset.trans (subset_insert ..) u,by omega,⟨a.inj,?_⟩,m,n⟩
  intro i hi j hj
  exact (f.edge i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)).trans (a.edge i hi j hj)

theorem run_sound {L : List Vertices} (hv : v ∈ s)
    (r : ∀ X ∈ L, G.ready s v d X) (b : run H v d k G s L) : G.endpoint s v d k := by
  induction k generalizing G s L with
  | zero => exact ⟨G,s,Subset.rfl,rfl,⟨fun _ _ _ _ h => h,fun _ _ _ _ => Iff.rfl⟩,b,rfl⟩
  | succ k ih =>
    cases k with
    | zero =>
      cases L with
      | nil => exact absurd b (empty_run H v d 0 G s)
      | cons X l =>
        have a := r X (by simp)
        exact ⟨_,_,subset_insert ..,card_insert_of_notMem (slot_free s),
          attach_old (slot_free s) X G,a.2.2,slot_nbr hv a.1 a.2.1 G⟩
    | succ k =>
      rw [run] at b
      obtain ⟨p,X,l,rfl,_,q⟩ := b
      exact endpoint_step hv (r X (by simp))
        (ih (mem_insert_of_mem hv) (fun _ h => next_ready h) q)
end

end A404254Lean.Graph
