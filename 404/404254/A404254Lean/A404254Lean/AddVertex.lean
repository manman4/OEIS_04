import A404254Lean.Roots

/-! Restoring one deleted vertex after relabeling the remaining vertices. -/
namespace A404254Lean.Graph
open Finset
open scoped Classical
noncomputable section
variable {s t : Vertices} {G H : Graph} {v z : ℕ} {f : ℕ → ℕ}

def attach (H : Graph) (z : ℕ) (X : Vertices) : Graph where
  adj i j := (i = z ∧ j ≠ z ∧ j ∈ X) ∨ (j = z ∧ i ≠ z ∧ i ∈ X) ∨
    (i ≠ z ∧ j ≠ z ∧ H.adj i j)
  symm := by
    rintro i j (h|h|⟨a,b,e⟩)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr ⟨b,a,H.symm e⟩)
  loop i := by
    rintro (⟨h,k,_⟩|⟨h,k,_⟩|⟨_,_,e⟩)
    · exact k h
    · exact k h
    · exact H.loop i e

theorem attach_old (hz : z ∉ t) (X : Vertices) (H : Graph) :
    Relabel H (H.attach z X) t id := by
  refine ⟨fun _ _ _ _ e => e, ?_⟩
  intro i hi j hj
  have a : i ≠ z := fun e => hz (e ▸ hi)
  have b : j ≠ z := fun e => hz (e ▸ hj)
  simp [attach,a,b]

theorem attach_nbr (hz : z ∉ t) (sub : s ⊆ t) (H : Graph) :
    (H.attach z s).nbr t z = s := by
  ext i
  simp only [nbr,mem_filter,attach]
  by_cases hi : i ∈ t
  · have ne' : i ≠ z := fun e => hz (e ▸ hi)
    simp [hi,ne']
  · simp [hi,show i ∉ s from fun h => hi (sub h)]

theorem extend_relabel (r : Relabel G H s f) (hv : v ∉ s) (hz : z ∉ s.image f) :
    ∃ g : ℕ → ℕ, (∀ i ∈ s, g i = f i) ∧ g v = z ∧
      Relabel G (H.attach z ((G.nbr s v).image f)) (insert v s) g ∧ (insert v s).image g = insert z (s.image f) := by
  let X := (G.nbr s v).image f
  let g := fun i => if i = v then z else f i
  have e : ∀ i ∈ s, i ≠ v := fun i hi h => hv (h ▸ hi)
  have d : ∀ i ∈ s, f i ≠ z := fun i hi h => hz (mem_image.mpr ⟨i,hi,h⟩)
  have a : ∀ i ∈ s, f i ∈ X ↔ G.adj v i := by
    intro i hi
    constructor
    · intro h
      obtain ⟨j,hj,q⟩ := mem_image.mp h
      obtain ⟨u,b⟩ := mem_filter.mp hj
      exact r.inj u hi q ▸ b
    · exact fun h => mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,rfl⟩
  refine ⟨g,fun i hi => if_neg (e i hi),by simp [g],⟨?_,?_⟩,?_⟩
  · intro i hi j hj
    change i ∈ insert v s at hi
    change j ∈ insert v s at hj
    rcases mem_insert.mp hi with rfl|hit <;> rcases mem_insert.mp hj with rfl|hjt
    · exact fun _ => rfl
    · simp [g,e j hjt,Ne.symm (d j hjt)]
    · simp [g,e i hit,d i hit]
    · simpa [g,e i hit,e j hjt] using (show f i = f j → i = j from fun h => r.inj hit hjt h)
  · intro i hi j hj
    rcases mem_insert.mp hi with rfl|hit <;> rcases mem_insert.mp hj with rfl|hjt
    · simp [g,Graph.loop]
    · simp [g,e j hjt,attach,d j hjt,-mem_image]
      exact a j hjt
    · rw [flip,flip (G:=G)]
      simp [g,e i hit,attach,d i hit,-mem_image]
      exact a i hit
    · simp [g,e i hit,e j hjt,attach,d i hit,d j hjt,r.edge i hit j hjt]
  · rw [image_insert,show g v = z by simp [g]]
    exact congrArg (insert z) (image_congr fun i hi => if_neg (e i hi))

theorem recover_vertex (r : Relabel G H s f) (hv : v ∉ s) (hz : z ∉ s.image f) :
    ∃ X ⊆ s.image f, ∃ g : ℕ → ℕ,
      Relabel G (H.attach z X) (insert v s) g ∧ (insert v s).image g = insert z (s.image f) := by
  obtain ⟨g,_,_,q,b⟩ := extend_relabel r hv hz
  exact ⟨_,image_subset_image (G.nbr_subset s v),g,q,b⟩

theorem recover_admissible (r : Relabel G H (t.erase v) f) (hv : v ∈ t)
    (hz : z ∉ (t.erase v).image f) (a : G.admissible t) :
    ∃ X ⊆ (t.erase v).image f, ∃ g : ℕ → ℕ,
      Relabel G (H.attach z X) t g ∧ t.image g = insert z ((t.erase v).image f) ∧
      (H.attach z X).admissible (insert z ((t.erase v).image f)) := by
  obtain ⟨X,hX,g,q,eq⟩ := recover_vertex r (notMem_erase v t) hz
  rw [insert_erase hv] at q eq
  exact ⟨X,hX,g,q,eq,eq ▸ adm_relabel q a⟩

end
end A404254Lean.Graph
