import A401266Lean.CyclicData

/-! Three pairs in the link of zero determine six points. Representatives
are grouped according to how the three pairs meet the three rotation orbits. -/

namespace A401266Lean.Cyclic
open Finset

def A : Points := {1,4}
def B : Points := {7,9}
def C : Points := {6,11}
def D : Points := {2,12}
def E : Points := {8,14}
def F : Points := {3,18}
def G : Points := {5,13}
def H : Points := {15,16}
def J : Points := {10,17}

def origin : Family := {A,B,C,D,E,F,G,H,J}

theorem origin_eq : row blocks V 0 = origin := by decide +kernel

theorem rot_pairs : A.image rot = B ∧ B.image rot = C ∧ C.image rot = A ∧
    D.image rot = E ∧ E.image rot = F ∧ F.image rot = D ∧
    G.image rot = H ∧ H.image rot = J ∧ J.image rot = G := by decide +kernel

def type1 : Family :=
  {A ∪ B ∪ C,
   D ∪ E ∪ F,
   G ∪ H ∪ J}

def type2 : Family :=
  {A ∪ B ∪ D,
   A ∪ B ∪ E,
   A ∪ B ∪ F,
   A ∪ B ∪ G,
   A ∪ B ∪ H,
   A ∪ B ∪ J,
   D ∪ E ∪ A,
   D ∪ E ∪ B,
   D ∪ E ∪ C,
   D ∪ E ∪ G,
   D ∪ E ∪ H,
   D ∪ E ∪ J,
   G ∪ H ∪ A,
   G ∪ H ∪ B,
   G ∪ H ∪ C,
   G ∪ H ∪ D,
   G ∪ H ∪ E,
   G ∪ H ∪ F}

def type3 : Family :=
  {A ∪ D ∪ G,
   A ∪ D ∪ H,
   A ∪ D ∪ J,
   A ∪ E ∪ G,
   A ∪ E ∪ H,
   A ∪ E ∪ J,
   A ∪ F ∪ G,
   A ∪ F ∪ H,
   A ∪ F ∪ J}

def seeds := type1 ∪ type2 ∪ type3

theorem representative_counts :
    type1.card = 3 ∧ type2.card = 18 ∧ type3.card = 9 ∧ seeds.card = 30 ∧
    ∀ t ∈ seeds, t.card = 6 ∧ t ⊆ V := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem representatives : ∀ P ∈ origin.powersetCard 3,
    P.biUnion id ∈ seeds ∨ (P.biUnion id).image rot ∈ seeds ∨
    ((P.biUnion id).image rot).image rot ∈ seeds := by decide +kernel

end A401266Lean.Cyclic
