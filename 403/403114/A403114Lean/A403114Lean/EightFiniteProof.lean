import A403114Lean.EightRupBridgeParts
import A403114Lean.EightRup41

namespace A403114

/-- The finite cover search succeeds for every assignment of its 28 edge bits. -/
theorem expandedEightCoverSearch_true (g : BitVec 28) :
    expandedEightCoverSearch g=true :=
  (eightPropSearch_bridge g).mpr
    (eightProp_true_of_cnf_unsat EightRup.c14371 _)

theorem eightCoverSearch_true (g : BitVec 28) : eightCoverSearch g=true := by
  rw [eightCoverSearch_eq_expanded]
  exact expandedEightCoverSearch_true g

end A403114
