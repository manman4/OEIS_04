import A403114Lean.EightPropReject
import A403114Lean.EightRupBase
namespace A403114
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem force_and3 (a b c : Prop) : ¬a ∨ ¬b ∨ ¬c ∨ (a ∧ b ∧ c) := by
  tauto

private theorem force_neg_and3 (a b c : Prop) : a ∨ b ∨ c ∨ (¬a ∧ ¬b ∧ ¬c) := by
  tauto

def eightCNFProps (e : Nat → Prop) (i : Nat) : Prop := match i with
  | 1 => (e 1)
  | 2 => (e 2)
  | 3 => (e 3)
  | 4 => (e 4)
  | 5 => (e 5)
  | 6 => (e 6)
  | 7 => (e 7)
  | 8 => (e 8)
  | 9 => (e 9)
  | 10 => (e 10)
  | 11 => (e 11)
  | 12 => (e 12)
  | 13 => (e 13)
  | 14 => (e 14)
  | 15 => (e 15)
  | 16 => (e 16)
  | 17 => (e 17)
  | 18 => (e 18)
  | 19 => (e 19)
  | 20 => (e 20)
  | 21 => (e 21)
  | 22 => (e 22)
  | 23 => (e 23)
  | 24 => (e 24)
  | 25 => (e 25)
  | 26 => (e 26)
  | 27 => (e 27)
  | 28 => (e 28)
  | 29 => ((e 1) ∧ (e 2) ∧ (e 8))
  | 30 => ((¬e 1) ∧ (¬e 2) ∧ (¬e 8))
  | 31 => ((e 1) ∧ (e 3) ∧ (e 9))
  | 32 => ((¬e 1) ∧ (¬e 3) ∧ (¬e 9))
  | 33 => ((e 1) ∧ (e 4) ∧ (e 10))
  | 34 => ((¬e 1) ∧ (¬e 4) ∧ (¬e 10))
  | 35 => ((e 1) ∧ (e 5) ∧ (e 11))
  | 36 => ((¬e 1) ∧ (¬e 5) ∧ (¬e 11))
  | 37 => ((e 1) ∧ (e 6) ∧ (e 12))
  | 38 => ((¬e 1) ∧ (¬e 6) ∧ (¬e 12))
  | 39 => ((e 1) ∧ (e 7) ∧ (e 13))
  | 40 => ((¬e 1) ∧ (¬e 7) ∧ (¬e 13))
  | 41 => ((e 2) ∧ (e 3) ∧ (e 14))
  | 42 => ((¬e 2) ∧ (¬e 3) ∧ (¬e 14))
  | 43 => ((e 2) ∧ (e 4) ∧ (e 15))
  | 44 => ((¬e 2) ∧ (¬e 4) ∧ (¬e 15))
  | 45 => ((e 2) ∧ (e 5) ∧ (e 16))
  | 46 => ((¬e 2) ∧ (¬e 5) ∧ (¬e 16))
  | 47 => ((e 2) ∧ (e 6) ∧ (e 17))
  | 48 => ((¬e 2) ∧ (¬e 6) ∧ (¬e 17))
  | 49 => ((e 2) ∧ (e 7) ∧ (e 18))
  | 50 => ((¬e 2) ∧ (¬e 7) ∧ (¬e 18))
  | 51 => ((e 3) ∧ (e 4) ∧ (e 19))
  | 52 => ((¬e 3) ∧ (¬e 4) ∧ (¬e 19))
  | 53 => ((e 3) ∧ (e 5) ∧ (e 20))
  | 54 => ((¬e 3) ∧ (¬e 5) ∧ (¬e 20))
  | 55 => ((e 3) ∧ (e 6) ∧ (e 21))
  | 56 => ((¬e 3) ∧ (¬e 6) ∧ (¬e 21))
  | 57 => ((e 3) ∧ (e 7) ∧ (e 22))
  | 58 => ((¬e 3) ∧ (¬e 7) ∧ (¬e 22))
  | 59 => ((e 4) ∧ (e 5) ∧ (e 23))
  | 60 => ((¬e 4) ∧ (¬e 5) ∧ (¬e 23))
  | 61 => ((e 4) ∧ (e 6) ∧ (e 24))
  | 62 => ((¬e 4) ∧ (¬e 6) ∧ (¬e 24))
  | 63 => ((e 4) ∧ (e 7) ∧ (e 25))
  | 64 => ((¬e 4) ∧ (¬e 7) ∧ (¬e 25))
  | 65 => ((e 5) ∧ (e 6) ∧ (e 26))
  | 66 => ((¬e 5) ∧ (¬e 6) ∧ (¬e 26))
  | 67 => ((e 5) ∧ (e 7) ∧ (e 27))
  | 68 => ((¬e 5) ∧ (¬e 7) ∧ (¬e 27))
  | 69 => ((e 6) ∧ (e 7) ∧ (e 28))
  | 70 => ((¬e 6) ∧ (¬e 7) ∧ (¬e 28))
  | 71 => ((e 8) ∧ (e 9) ∧ (e 14))
  | 72 => ((¬e 8) ∧ (¬e 9) ∧ (¬e 14))
  | 73 => ((e 8) ∧ (e 10) ∧ (e 15))
  | 74 => ((¬e 8) ∧ (¬e 10) ∧ (¬e 15))
  | 75 => ((e 8) ∧ (e 11) ∧ (e 16))
  | 76 => ((¬e 8) ∧ (¬e 11) ∧ (¬e 16))
  | 77 => ((e 8) ∧ (e 12) ∧ (e 17))
  | 78 => ((¬e 8) ∧ (¬e 12) ∧ (¬e 17))
  | 79 => ((e 8) ∧ (e 13) ∧ (e 18))
  | 80 => ((¬e 8) ∧ (¬e 13) ∧ (¬e 18))
  | 81 => ((e 9) ∧ (e 10) ∧ (e 19))
  | 82 => ((¬e 9) ∧ (¬e 10) ∧ (¬e 19))
  | 83 => ((e 9) ∧ (e 11) ∧ (e 20))
  | 84 => ((¬e 9) ∧ (¬e 11) ∧ (¬e 20))
  | 85 => ((e 9) ∧ (e 12) ∧ (e 21))
  | 86 => ((¬e 9) ∧ (¬e 12) ∧ (¬e 21))
  | 87 => ((e 9) ∧ (e 13) ∧ (e 22))
  | 88 => ((¬e 9) ∧ (¬e 13) ∧ (¬e 22))
  | 89 => ((e 10) ∧ (e 11) ∧ (e 23))
  | 90 => ((¬e 10) ∧ (¬e 11) ∧ (¬e 23))
  | 91 => ((e 10) ∧ (e 12) ∧ (e 24))
  | 92 => ((¬e 10) ∧ (¬e 12) ∧ (¬e 24))
  | 93 => ((e 10) ∧ (e 13) ∧ (e 25))
  | 94 => ((¬e 10) ∧ (¬e 13) ∧ (¬e 25))
  | 95 => ((e 11) ∧ (e 12) ∧ (e 26))
  | 96 => ((¬e 11) ∧ (¬e 12) ∧ (¬e 26))
  | 97 => ((e 11) ∧ (e 13) ∧ (e 27))
  | 98 => ((¬e 11) ∧ (¬e 13) ∧ (¬e 27))
  | 99 => ((e 12) ∧ (e 13) ∧ (e 28))
  | 100 => ((¬e 12) ∧ (¬e 13) ∧ (¬e 28))
  | 101 => ((e 14) ∧ (e 15) ∧ (e 19))
  | 102 => ((¬e 14) ∧ (¬e 15) ∧ (¬e 19))
  | 103 => ((e 14) ∧ (e 16) ∧ (e 20))
  | 104 => ((¬e 14) ∧ (¬e 16) ∧ (¬e 20))
  | 105 => ((e 14) ∧ (e 17) ∧ (e 21))
  | 106 => ((¬e 14) ∧ (¬e 17) ∧ (¬e 21))
  | 107 => ((e 14) ∧ (e 18) ∧ (e 22))
  | 108 => ((¬e 14) ∧ (¬e 18) ∧ (¬e 22))
  | 109 => ((e 15) ∧ (e 16) ∧ (e 23))
  | 110 => ((¬e 15) ∧ (¬e 16) ∧ (¬e 23))
  | 111 => ((e 15) ∧ (e 17) ∧ (e 24))
  | 112 => ((¬e 15) ∧ (¬e 17) ∧ (¬e 24))
  | 113 => ((e 15) ∧ (e 18) ∧ (e 25))
  | 114 => ((¬e 15) ∧ (¬e 18) ∧ (¬e 25))
  | 115 => ((e 16) ∧ (e 17) ∧ (e 26))
  | 116 => ((¬e 16) ∧ (¬e 17) ∧ (¬e 26))
  | 117 => ((e 16) ∧ (e 18) ∧ (e 27))
  | 118 => ((¬e 16) ∧ (¬e 18) ∧ (¬e 27))
  | 119 => ((e 17) ∧ (e 18) ∧ (e 28))
  | 120 => ((¬e 17) ∧ (¬e 18) ∧ (¬e 28))
  | 121 => ((e 19) ∧ (e 20) ∧ (e 23))
  | 122 => ((¬e 19) ∧ (¬e 20) ∧ (¬e 23))
  | 123 => ((e 19) ∧ (e 21) ∧ (e 24))
  | 124 => ((¬e 19) ∧ (¬e 21) ∧ (¬e 24))
  | 125 => ((e 19) ∧ (e 22) ∧ (e 25))
  | 126 => ((¬e 19) ∧ (¬e 22) ∧ (¬e 25))
  | 127 => ((e 20) ∧ (e 21) ∧ (e 26))
  | 128 => ((¬e 20) ∧ (¬e 21) ∧ (¬e 26))
  | 129 => ((e 20) ∧ (e 22) ∧ (e 27))
  | 130 => ((¬e 20) ∧ (¬e 22) ∧ (¬e 27))
  | 131 => ((e 21) ∧ (e 22) ∧ (e 28))
  | 132 => ((¬e 21) ∧ (¬e 22) ∧ (¬e 28))
  | 133 => ((e 23) ∧ (e 24) ∧ (e 26))
  | 134 => ((¬e 23) ∧ (¬e 24) ∧ (¬e 26))
  | 135 => ((e 23) ∧ (e 25) ∧ (e 27))
  | 136 => ((¬e 23) ∧ (¬e 25) ∧ (¬e 27))
  | 137 => ((e 24) ∧ (e 25) ∧ (e 28))
  | 138 => ((¬e 24) ∧ (¬e 25) ∧ (¬e 28))
  | 139 => ((e 26) ∧ (e 27) ∧ (e 28))
  | 140 => ((¬e 26) ∧ (¬e 27) ∧ (¬e 28))
  | _ => False

def eightCNFPart0 (p : Nat → Prop) : Prop :=
  (((((((¬p 1) ∨ (¬p 2) ∨ (¬p 3) ∨ (¬p 8) ∨ (¬p 9) ∨ (¬p 14)) ∧ ((p 1) ∨ (p 2) ∨ (p 3) ∨ (p 8) ∨ (p 9) ∨ (p 14))) ∧ (((¬p 1) ∨ (¬p 2) ∨ (¬p 4) ∨ (¬p 8) ∨ (¬p 10) ∨ (¬p 15)) ∧ (((p 1) ∨ (p 2) ∨ (p 4) ∨ (p 8) ∨ (p 10) ∨ (p 15)) ∧ ((¬p 1) ∨ (¬p 2) ∨ (¬p 5) ∨ (¬p 8) ∨ (¬p 11) ∨ (¬p 16))))) ∧ ((((p 1) ∨ (p 2) ∨ (p 5) ∨ (p 8) ∨ (p 11) ∨ (p 16)) ∧ ((¬p 1) ∨ (¬p 2) ∨ (¬p 6) ∨ (¬p 8) ∨ (¬p 12) ∨ (¬p 17))) ∧ (((p 1) ∨ (p 2) ∨ (p 6) ∨ (p 8) ∨ (p 12) ∨ (p 17)) ∧ (((¬p 1) ∨ (¬p 2) ∨ (¬p 7) ∨ (¬p 8) ∨ (¬p 13) ∨ (¬p 18)) ∧ ((p 1) ∨ (p 2) ∨ (p 7) ∨ (p 8) ∨ (p 13) ∨ (p 18)))))) ∧ (((((¬p 1) ∨ (¬p 3) ∨ (¬p 4) ∨ (¬p 9) ∨ (¬p 10) ∨ (¬p 19)) ∧ ((p 1) ∨ (p 3) ∨ (p 4) ∨ (p 9) ∨ (p 10) ∨ (p 19))) ∧ (((¬p 1) ∨ (¬p 3) ∨ (¬p 5) ∨ (¬p 9) ∨ (¬p 11) ∨ (¬p 20)) ∧ (((p 1) ∨ (p 3) ∨ (p 5) ∨ (p 9) ∨ (p 11) ∨ (p 20)) ∧ ((¬p 1) ∨ (¬p 3) ∨ (¬p 6) ∨ (¬p 9) ∨ (¬p 12) ∨ (¬p 21))))) ∧ ((((p 1) ∨ (p 3) ∨ (p 6) ∨ (p 9) ∨ (p 12) ∨ (p 21)) ∧ (((¬p 1) ∨ (¬p 3) ∨ (¬p 7) ∨ (¬p 9) ∨ (¬p 13) ∨ (¬p 22)) ∧ ((p 1) ∨ (p 3) ∨ (p 7) ∨ (p 9) ∨ (p 13) ∨ (p 22)))) ∧ (((¬p 1) ∨ (¬p 4) ∨ (¬p 5) ∨ (¬p 10) ∨ (¬p 11) ∨ (¬p 23)) ∧ (((p 1) ∨ (p 4) ∨ (p 5) ∨ (p 10) ∨ (p 11) ∨ (p 23)) ∧ ((¬p 1) ∨ (¬p 4) ∨ (¬p 6) ∨ (¬p 10) ∨ (¬p 12) ∨ (¬p 24))))))) ∧ ((((((p 1) ∨ (p 4) ∨ (p 6) ∨ (p 10) ∨ (p 12) ∨ (p 24)) ∧ ((¬p 1) ∨ (¬p 4) ∨ (¬p 7) ∨ (¬p 10) ∨ (¬p 13) ∨ (¬p 25))) ∧ (((p 1) ∨ (p 4) ∨ (p 7) ∨ (p 10) ∨ (p 13) ∨ (p 25)) ∧ (((¬p 1) ∨ (¬p 5) ∨ (¬p 6) ∨ (¬p 11) ∨ (¬p 12) ∨ (¬p 26)) ∧ ((p 1) ∨ (p 5) ∨ (p 6) ∨ (p 11) ∨ (p 12) ∨ (p 26))))) ∧ ((((¬p 1) ∨ (¬p 5) ∨ (¬p 7) ∨ (¬p 11) ∨ (¬p 13) ∨ (¬p 27)) ∧ ((p 1) ∨ (p 5) ∨ (p 7) ∨ (p 11) ∨ (p 13) ∨ (p 27))) ∧ (((¬p 1) ∨ (¬p 6) ∨ (¬p 7) ∨ (¬p 12) ∨ (¬p 13) ∨ (¬p 28)) ∧ (((p 1) ∨ (p 6) ∨ (p 7) ∨ (p 12) ∨ (p 13) ∨ (p 28)) ∧ ((¬p 2) ∨ (¬p 3) ∨ (¬p 4) ∨ (¬p 14) ∨ (¬p 15) ∨ (¬p 19)))))) ∧ (((((p 2) ∨ (p 3) ∨ (p 4) ∨ (p 14) ∨ (p 15) ∨ (p 19)) ∧ ((¬p 2) ∨ (¬p 3) ∨ (¬p 5) ∨ (¬p 14) ∨ (¬p 16) ∨ (¬p 20))) ∧ (((p 2) ∨ (p 3) ∨ (p 5) ∨ (p 14) ∨ (p 16) ∨ (p 20)) ∧ (((¬p 2) ∨ (¬p 3) ∨ (¬p 6) ∨ (¬p 14) ∨ (¬p 17) ∨ (¬p 21)) ∧ ((p 2) ∨ (p 3) ∨ (p 6) ∨ (p 14) ∨ (p 17) ∨ (p 21))))) ∧ ((((¬p 2) ∨ (¬p 3) ∨ (¬p 7) ∨ (¬p 14) ∨ (¬p 18) ∨ (¬p 22)) ∧ (((p 2) ∨ (p 3) ∨ (p 7) ∨ (p 14) ∨ (p 18) ∨ (p 22)) ∧ ((¬p 2) ∨ (¬p 4) ∨ (¬p 5) ∨ (¬p 15) ∨ (¬p 16) ∨ (¬p 23)))) ∧ (((p 2) ∨ (p 4) ∨ (p 5) ∨ (p 15) ∨ (p 16) ∨ (p 23)) ∧ (((¬p 2) ∨ (¬p 4) ∨ (¬p 6) ∨ (¬p 15) ∨ (¬p 17) ∨ (¬p 24)) ∧ ((p 2) ∨ (p 4) ∨ (p 6) ∨ (p 15) ∨ (p 17) ∨ (p 24))))))))

theorem eightCNFPart0_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart0 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 1) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 2) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 3) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 8) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 9) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 14) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject105 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 1) := (fun z => hn (Or.inl z))
    let a1 : (¬p 2) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 3) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 8) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 9) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 14) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject105 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 1) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 2) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 4) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 8) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 10) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 15) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject153 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 1) := (fun z => hn (Or.inl z))
    let a1 : (¬p 2) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 4) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 8) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 10) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 15) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject153 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 1) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 2) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 5) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 8) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 11) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 16) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject217 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 1) := (fun z => hn (Or.inl z))
    let a1 : (¬p 2) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 5) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 8) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 11) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 16) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject217 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 1) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 2) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 6) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 8) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 12) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 17) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject300 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 1) := (fun z => hn (Or.inl z))
    let a1 : (¬p 2) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 6) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 8) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 12) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 17) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject300 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 1) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 2) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 7) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 8) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 13) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 18) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject405 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 1) := (fun z => hn (Or.inl z))
    let a1 : (¬p 2) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 7) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 8) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 13) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 18) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject405 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 1) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 3) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 4) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 9) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 10) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 19) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject166 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 1) := (fun z => hn (Or.inl z))
    let a1 : (¬p 3) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 4) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 9) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 10) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 19) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject166 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 1) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 3) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 5) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 9) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 11) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 20) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject230 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 1) := (fun z => hn (Or.inl z))
    let a1 : (¬p 3) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 5) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 9) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 11) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 20) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject230 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 1) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 3) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 6) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 9) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 12) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 21) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject313 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 1) := (fun z => hn (Or.inl z))
    let a1 : (¬p 3) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 6) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 9) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 12) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 21) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject313 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 1) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 3) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 7) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 9) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 13) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 22) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject418 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 1) := (fun z => hn (Or.inl z))
    let a1 : (¬p 3) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 7) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 9) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 13) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 22) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject418 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 1) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 4) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 5) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 10) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 11) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 23) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject246 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 1) := (fun z => hn (Or.inl z))
    let a1 : (¬p 4) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 5) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 10) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 11) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 23) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject246 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 1) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 4) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 6) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 10) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 12) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 24) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject329 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 1) := (fun z => hn (Or.inl z))
    let a1 : (¬p 4) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 6) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 10) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 12) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 24) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject329 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 1) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 4) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 7) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 10) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 13) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 25) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject434 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 1) := (fun z => hn (Or.inl z))
    let a1 : (¬p 4) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 7) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 10) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 13) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 25) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject434 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 1) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 5) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 6) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 11) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 12) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 26) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject348 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 1) := (fun z => hn (Or.inl z))
    let a1 : (¬p 5) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 6) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 11) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 12) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 26) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject348 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 1) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 5) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 7) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 11) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 13) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 27) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject453 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 1) := (fun z => hn (Or.inl z))
    let a1 : (¬p 5) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 7) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 11) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 13) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 27) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject453 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 1) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 6) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 7) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 12) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 13) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 28) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject475 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 1) := (fun z => hn (Or.inl z))
    let a1 : (¬p 6) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 7) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 12) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 13) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 28) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject475 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 2) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 3) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 4) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 14) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 15) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 19) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject169 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 2) := (fun z => hn (Or.inl z))
    let a1 : (¬p 3) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 4) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 14) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 15) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 19) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject169 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 2) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 3) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 5) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 14) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 16) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 20) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject233 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 2) := (fun z => hn (Or.inl z))
    let a1 : (¬p 3) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 5) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 14) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 16) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 20) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject233 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 2) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 3) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 6) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 14) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 17) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 21) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject316 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 2) := (fun z => hn (Or.inl z))
    let a1 : (¬p 3) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 6) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 14) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 17) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 21) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject316 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 2) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 3) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 7) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 14) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 18) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 22) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject421 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 2) := (fun z => hn (Or.inl z))
    let a1 : (¬p 3) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 7) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 14) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 18) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 22) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject421 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 2) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 4) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 5) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 15) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 16) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 23) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject249 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 2) := (fun z => hn (Or.inl z))
    let a1 : (¬p 4) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 5) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 15) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 16) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 23) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject249 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 2) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 4) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 6) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 15) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 17) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 24) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject332 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 2) := (fun z => hn (Or.inl z))
    let a1 : (¬p 4) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 6) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 15) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 17) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 24) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject332 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩⟩⟩⟩

def eightCNFPart1 (p : Nat → Prop) : Prop :=
  (((((((¬p 2) ∨ (¬p 4) ∨ (¬p 7) ∨ (¬p 15) ∨ (¬p 18) ∨ (¬p 25)) ∧ ((p 2) ∨ (p 4) ∨ (p 7) ∨ (p 15) ∨ (p 18) ∨ (p 25))) ∧ (((¬p 2) ∨ (¬p 5) ∨ (¬p 6) ∨ (¬p 16) ∨ (¬p 17) ∨ (¬p 26)) ∧ (((p 2) ∨ (p 5) ∨ (p 6) ∨ (p 16) ∨ (p 17) ∨ (p 26)) ∧ ((¬p 2) ∨ (¬p 5) ∨ (¬p 7) ∨ (¬p 16) ∨ (¬p 18) ∨ (¬p 27))))) ∧ ((((p 2) ∨ (p 5) ∨ (p 7) ∨ (p 16) ∨ (p 18) ∨ (p 27)) ∧ ((¬p 2) ∨ (¬p 6) ∨ (¬p 7) ∨ (¬p 17) ∨ (¬p 18) ∨ (¬p 28))) ∧ (((p 2) ∨ (p 6) ∨ (p 7) ∨ (p 17) ∨ (p 18) ∨ (p 28)) ∧ (((¬p 3) ∨ (¬p 4) ∨ (¬p 5) ∨ (¬p 19) ∨ (¬p 20) ∨ (¬p 23)) ∧ ((p 3) ∨ (p 4) ∨ (p 5) ∨ (p 19) ∨ (p 20) ∨ (p 23)))))) ∧ (((((¬p 3) ∨ (¬p 4) ∨ (¬p 6) ∨ (¬p 19) ∨ (¬p 21) ∨ (¬p 24)) ∧ ((p 3) ∨ (p 4) ∨ (p 6) ∨ (p 19) ∨ (p 21) ∨ (p 24))) ∧ (((¬p 3) ∨ (¬p 4) ∨ (¬p 7) ∨ (¬p 19) ∨ (¬p 22) ∨ (¬p 25)) ∧ (((p 3) ∨ (p 4) ∨ (p 7) ∨ (p 19) ∨ (p 22) ∨ (p 25)) ∧ ((¬p 3) ∨ (¬p 5) ∨ (¬p 6) ∨ (¬p 20) ∨ (¬p 21) ∨ (¬p 26))))) ∧ ((((p 3) ∨ (p 5) ∨ (p 6) ∨ (p 20) ∨ (p 21) ∨ (p 26)) ∧ (((¬p 3) ∨ (¬p 5) ∨ (¬p 7) ∨ (¬p 20) ∨ (¬p 22) ∨ (¬p 27)) ∧ ((p 3) ∨ (p 5) ∨ (p 7) ∨ (p 20) ∨ (p 22) ∨ (p 27)))) ∧ (((¬p 3) ∨ (¬p 6) ∨ (¬p 7) ∨ (¬p 21) ∨ (¬p 22) ∨ (¬p 28)) ∧ (((p 3) ∨ (p 6) ∨ (p 7) ∨ (p 21) ∨ (p 22) ∨ (p 28)) ∧ ((¬p 4) ∨ (¬p 5) ∨ (¬p 6) ∨ (¬p 23) ∨ (¬p 24) ∨ (¬p 26))))))) ∧ ((((((p 4) ∨ (p 5) ∨ (p 6) ∨ (p 23) ∨ (p 24) ∨ (p 26)) ∧ ((¬p 4) ∨ (¬p 5) ∨ (¬p 7) ∨ (¬p 23) ∨ (¬p 25) ∨ (¬p 27))) ∧ (((p 4) ∨ (p 5) ∨ (p 7) ∨ (p 23) ∨ (p 25) ∨ (p 27)) ∧ (((¬p 4) ∨ (¬p 6) ∨ (¬p 7) ∨ (¬p 24) ∨ (¬p 25) ∨ (¬p 28)) ∧ ((p 4) ∨ (p 6) ∨ (p 7) ∨ (p 24) ∨ (p 25) ∨ (p 28))))) ∧ ((((¬p 5) ∨ (¬p 6) ∨ (¬p 7) ∨ (¬p 26) ∨ (¬p 27) ∨ (¬p 28)) ∧ (((p 5) ∨ (p 6) ∨ (p 7) ∨ (p 26) ∨ (p 27) ∨ (p 28)) ∧ ((¬p 8) ∨ (¬p 9) ∨ (¬p 10) ∨ (¬p 14) ∨ (¬p 15) ∨ (¬p 19)))) ∧ (((p 8) ∨ (p 9) ∨ (p 10) ∨ (p 14) ∨ (p 15) ∨ (p 19)) ∧ (((¬p 8) ∨ (¬p 9) ∨ (¬p 11) ∨ (¬p 14) ∨ (¬p 16) ∨ (¬p 20)) ∧ ((p 8) ∨ (p 9) ∨ (p 11) ∨ (p 14) ∨ (p 16) ∨ (p 20)))))) ∧ (((((¬p 8) ∨ (¬p 9) ∨ (¬p 12) ∨ (¬p 14) ∨ (¬p 17) ∨ (¬p 21)) ∧ ((p 8) ∨ (p 9) ∨ (p 12) ∨ (p 14) ∨ (p 17) ∨ (p 21))) ∧ (((¬p 8) ∨ (¬p 9) ∨ (¬p 13) ∨ (¬p 14) ∨ (¬p 18) ∨ (¬p 22)) ∧ (((p 8) ∨ (p 9) ∨ (p 13) ∨ (p 14) ∨ (p 18) ∨ (p 22)) ∧ ((¬p 8) ∨ (¬p 10) ∨ (¬p 11) ∨ (¬p 15) ∨ (¬p 16) ∨ (¬p 23))))) ∧ ((((p 8) ∨ (p 10) ∨ (p 11) ∨ (p 15) ∨ (p 16) ∨ (p 23)) ∧ (((¬p 8) ∨ (¬p 10) ∨ (¬p 12) ∨ (¬p 15) ∨ (¬p 17) ∨ (¬p 24)) ∧ ((p 8) ∨ (p 10) ∨ (p 12) ∨ (p 15) ∨ (p 17) ∨ (p 24)))) ∧ (((¬p 8) ∨ (¬p 10) ∨ (¬p 13) ∨ (¬p 15) ∨ (¬p 18) ∨ (¬p 25)) ∧ (((p 8) ∨ (p 10) ∨ (p 13) ∨ (p 15) ∨ (p 18) ∨ (p 25)) ∧ ((¬p 8) ∨ (¬p 11) ∨ (¬p 12) ∨ (¬p 16) ∨ (¬p 17) ∨ (¬p 26))))))))

theorem eightCNFPart1_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart1 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 2) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 4) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 7) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 15) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 18) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 25) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject437 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 2) := (fun z => hn (Or.inl z))
    let a1 : (¬p 4) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 7) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 15) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 18) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 25) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject437 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 2) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 5) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 6) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 16) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 17) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 26) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject351 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 2) := (fun z => hn (Or.inl z))
    let a1 : (¬p 5) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 6) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 16) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 17) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 26) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject351 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 2) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 5) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 7) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 16) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 18) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 27) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject456 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 2) := (fun z => hn (Or.inl z))
    let a1 : (¬p 5) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 7) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 16) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 18) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 27) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject456 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 2) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 6) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 7) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 17) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 18) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 28) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject478 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 2) := (fun z => hn (Or.inl z))
    let a1 : (¬p 6) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 7) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 17) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 18) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 28) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject478 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 3) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 4) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 5) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 19) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 20) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 23) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject252 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 3) := (fun z => hn (Or.inl z))
    let a1 : (¬p 4) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 5) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 19) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 20) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 23) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject252 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 3) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 4) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 6) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 19) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 21) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 24) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject335 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 3) := (fun z => hn (Or.inl z))
    let a1 : (¬p 4) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 6) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 19) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 21) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 24) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject335 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 3) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 4) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 7) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 19) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 22) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 25) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject440 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 3) := (fun z => hn (Or.inl z))
    let a1 : (¬p 4) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 7) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 19) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 22) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 25) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject440 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 3) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 5) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 6) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 20) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 21) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 26) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject354 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 3) := (fun z => hn (Or.inl z))
    let a1 : (¬p 5) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 6) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 20) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 21) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 26) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject354 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 3) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 5) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 7) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 20) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 22) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 27) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject459 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 3) := (fun z => hn (Or.inl z))
    let a1 : (¬p 5) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 7) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 20) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 22) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 27) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject459 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 3) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 6) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 7) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 21) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 22) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 28) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject481 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 3) := (fun z => hn (Or.inl z))
    let a1 : (¬p 6) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 7) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 21) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 22) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 28) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject481 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 4) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 5) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 6) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 23) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 24) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 26) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject357 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 4) := (fun z => hn (Or.inl z))
    let a1 : (¬p 5) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 6) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 23) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 24) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 26) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject357 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 4) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 5) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 7) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 23) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 25) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 27) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject462 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 4) := (fun z => hn (Or.inl z))
    let a1 : (¬p 5) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 7) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 23) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 25) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 27) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject462 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 4) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 6) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 7) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 24) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 25) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 28) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject484 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 4) := (fun z => hn (Or.inl z))
    let a1 : (¬p 6) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 7) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 24) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 25) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 28) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject484 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 5) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 6) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 7) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 26) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 27) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 28) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject487 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 5) := (fun z => hn (Or.inl z))
    let a1 : (¬p 6) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 7) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 26) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 27) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 28) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject487 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 8) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 9) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 10) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 14) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 15) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 19) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject178 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 8) := (fun z => hn (Or.inl z))
    let a1 : (¬p 9) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 10) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 14) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 15) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 19) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject178 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 8) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 9) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 11) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 14) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 16) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 20) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject114 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 8) := (fun z => hn (Or.inl z))
    let a1 : (¬p 9) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 11) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 14) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 16) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 20) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject114 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 8) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 9) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 12) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 14) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 17) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 21) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject118 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 8) := (fun z => hn (Or.inl z))
    let a1 : (¬p 9) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 12) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 14) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 17) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 21) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject118 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 8) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 9) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 13) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 14) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 18) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 22) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject125 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 8) := (fun z => hn (Or.inl z))
    let a1 : (¬p 9) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 13) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 14) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 18) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 22) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject125 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 8) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 10) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 11) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 15) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 16) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 23) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject66 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 8) := (fun z => hn (Or.inl z))
    let a1 : (¬p 10) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 11) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 15) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 16) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 23) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject66 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 8) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 10) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 12) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 15) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 17) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 24) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject70 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 8) := (fun z => hn (Or.inl z))
    let a1 : (¬p 10) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 12) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 15) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 17) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 24) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject70 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 8) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 10) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 13) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 15) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 18) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 25) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject77 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 8) := (fun z => hn (Or.inl z))
    let a1 : (¬p 10) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 13) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 15) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 18) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 25) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject77 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 8) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 11) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 12) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 16) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 17) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 26) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject72 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩⟩⟩⟩

def eightCNFPart2 (p : Nat → Prop) : Prop :=
  (((((((p 8) ∨ (p 11) ∨ (p 12) ∨ (p 16) ∨ (p 17) ∨ (p 26)) ∧ ((¬p 8) ∨ (¬p 11) ∨ (¬p 13) ∨ (¬p 16) ∨ (¬p 18) ∨ (¬p 27))) ∧ (((p 8) ∨ (p 11) ∨ (p 13) ∨ (p 16) ∨ (p 18) ∨ (p 27)) ∧ (((¬p 8) ∨ (¬p 12) ∨ (¬p 13) ∨ (¬p 17) ∨ (¬p 18) ∨ (¬p 28)) ∧ ((p 8) ∨ (p 12) ∨ (p 13) ∨ (p 17) ∨ (p 18) ∨ (p 28))))) ∧ ((((¬p 9) ∨ (¬p 10) ∨ (¬p 11) ∨ (¬p 19) ∨ (¬p 20) ∨ (¬p 23)) ∧ ((p 9) ∨ (p 10) ∨ (p 11) ∨ (p 19) ∨ (p 20) ∨ (p 23))) ∧ (((¬p 9) ∨ (¬p 10) ∨ (¬p 12) ∨ (¬p 19) ∨ (¬p 21) ∨ (¬p 24)) ∧ (((p 9) ∨ (p 10) ∨ (p 12) ∨ (p 19) ∨ (p 21) ∨ (p 24)) ∧ ((¬p 9) ∨ (¬p 10) ∨ (¬p 13) ∨ (¬p 19) ∨ (¬p 22) ∨ (¬p 25)))))) ∧ (((((p 9) ∨ (p 10) ∨ (p 13) ∨ (p 19) ∨ (p 22) ∨ (p 25)) ∧ ((¬p 9) ∨ (¬p 11) ∨ (¬p 12) ∨ (¬p 20) ∨ (¬p 21) ∨ (¬p 26))) ∧ (((p 9) ∨ (p 11) ∨ (p 12) ∨ (p 20) ∨ (p 21) ∨ (p 26)) ∧ (((¬p 9) ∨ (¬p 11) ∨ (¬p 13) ∨ (¬p 20) ∨ (¬p 22) ∨ (¬p 27)) ∧ ((p 9) ∨ (p 11) ∨ (p 13) ∨ (p 20) ∨ (p 22) ∨ (p 27))))) ∧ ((((¬p 9) ∨ (¬p 12) ∨ (¬p 13) ∨ (¬p 21) ∨ (¬p 22) ∨ (¬p 28)) ∧ (((p 9) ∨ (p 12) ∨ (p 13) ∨ (p 21) ∨ (p 22) ∨ (p 28)) ∧ ((¬p 10) ∨ (¬p 11) ∨ (¬p 12) ∨ (¬p 23) ∨ (¬p 24) ∨ (¬p 26)))) ∧ (((p 10) ∨ (p 11) ∨ (p 12) ∨ (p 23) ∨ (p 24) ∨ (p 26)) ∧ (((¬p 10) ∨ (¬p 11) ∨ (¬p 13) ∨ (¬p 23) ∨ (¬p 25) ∨ (¬p 27)) ∧ ((p 10) ∨ (p 11) ∨ (p 13) ∨ (p 23) ∨ (p 25) ∨ (p 27))))))) ∧ ((((((¬p 10) ∨ (¬p 12) ∨ (¬p 13) ∨ (¬p 24) ∨ (¬p 25) ∨ (¬p 28)) ∧ ((p 10) ∨ (p 12) ∨ (p 13) ∨ (p 24) ∨ (p 25) ∨ (p 28))) ∧ (((¬p 11) ∨ (¬p 12) ∨ (¬p 13) ∨ (¬p 26) ∨ (¬p 27) ∨ (¬p 28)) ∧ (((p 11) ∨ (p 12) ∨ (p 13) ∨ (p 26) ∨ (p 27) ∨ (p 28)) ∧ ((¬p 14) ∨ (¬p 15) ∨ (¬p 16) ∨ (¬p 19) ∨ (¬p 20) ∨ (¬p 23))))) ∧ ((((p 14) ∨ (p 15) ∨ (p 16) ∨ (p 19) ∨ (p 20) ∨ (p 23)) ∧ (((¬p 14) ∨ (¬p 15) ∨ (¬p 17) ∨ (¬p 19) ∨ (¬p 21) ∨ (¬p 24)) ∧ ((p 14) ∨ (p 15) ∨ (p 17) ∨ (p 19) ∨ (p 21) ∨ (p 24)))) ∧ (((¬p 14) ∨ (¬p 15) ∨ (¬p 18) ∨ (¬p 19) ∨ (¬p 22) ∨ (¬p 25)) ∧ (((p 14) ∨ (p 15) ∨ (p 18) ∨ (p 19) ∨ (p 22) ∨ (p 25)) ∧ ((¬p 14) ∨ (¬p 16) ∨ (¬p 17) ∨ (¬p 20) ∨ (¬p 21) ∨ (¬p 26)))))) ∧ (((((p 14) ∨ (p 16) ∨ (p 17) ∨ (p 20) ∨ (p 21) ∨ (p 26)) ∧ ((¬p 14) ∨ (¬p 16) ∨ (¬p 18) ∨ (¬p 20) ∨ (¬p 22) ∨ (¬p 27))) ∧ (((p 14) ∨ (p 16) ∨ (p 18) ∨ (p 20) ∨ (p 22) ∨ (p 27)) ∧ (((¬p 14) ∨ (¬p 17) ∨ (¬p 18) ∨ (¬p 21) ∨ (¬p 22) ∨ (¬p 28)) ∧ ((p 14) ∨ (p 17) ∨ (p 18) ∨ (p 21) ∨ (p 22) ∨ (p 28))))) ∧ ((((¬p 15) ∨ (¬p 16) ∨ (¬p 17) ∨ (¬p 23) ∨ (¬p 24) ∨ (¬p 26)) ∧ (((p 15) ∨ (p 16) ∨ (p 17) ∨ (p 23) ∨ (p 24) ∨ (p 26)) ∧ ((¬p 15) ∨ (¬p 16) ∨ (¬p 18) ∨ (¬p 23) ∨ (¬p 25) ∨ (¬p 27)))) ∧ (((p 15) ∨ (p 16) ∨ (p 18) ∨ (p 23) ∨ (p 25) ∨ (p 27)) ∧ (((¬p 15) ∨ (¬p 17) ∨ (¬p 18) ∨ (¬p 24) ∨ (¬p 25) ∨ (¬p 28)) ∧ ((p 15) ∨ (p 17) ∨ (p 18) ∨ (p 24) ∨ (p 25) ∨ (p 28))))))))

theorem eightCNFPart2_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart2 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 8) := (fun z => hn (Or.inl z))
    let a1 : (¬p 11) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 12) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 16) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 17) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 26) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject72 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 8) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 11) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 13) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 16) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 18) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 27) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject79 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 8) := (fun z => hn (Or.inl z))
    let a1 : (¬p 11) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 13) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 16) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 18) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 27) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject79 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 8) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 12) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 13) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 17) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 18) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 28) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject82 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 8) := (fun z => hn (Or.inl z))
    let a1 : (¬p 12) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 13) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 17) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 18) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 28) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject82 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 9) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 10) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 11) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 19) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 20) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 23) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject31 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 9) := (fun z => hn (Or.inl z))
    let a1 : (¬p 10) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 11) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 19) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 20) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 23) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject31 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 9) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 10) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 12) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 19) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 21) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 24) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject35 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 9) := (fun z => hn (Or.inl z))
    let a1 : (¬p 10) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 12) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 19) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 21) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 24) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject35 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 9) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 10) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 13) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 19) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 22) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 25) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject42 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 9) := (fun z => hn (Or.inl z))
    let a1 : (¬p 10) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 13) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 19) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 22) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 25) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject42 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 9) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 11) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 12) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 20) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 21) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 26) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject37 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 9) := (fun z => hn (Or.inl z))
    let a1 : (¬p 11) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 12) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 20) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 21) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 26) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject37 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 9) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 11) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 13) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 20) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 22) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 27) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject44 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 9) := (fun z => hn (Or.inl z))
    let a1 : (¬p 11) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 13) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 20) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 22) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 27) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject44 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 9) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 12) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 13) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 21) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 22) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 28) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject47 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 9) := (fun z => hn (Or.inl z))
    let a1 : (¬p 12) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 13) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 21) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 22) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 28) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject47 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 10) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 11) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 12) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 23) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 24) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 26) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject38 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 10) := (fun z => hn (Or.inl z))
    let a1 : (¬p 11) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 12) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 23) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 24) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 26) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject38 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 10) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 11) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 13) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 23) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 25) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 27) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject45 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 10) := (fun z => hn (Or.inl z))
    let a1 : (¬p 11) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 13) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 23) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 25) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 27) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject45 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 10) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 12) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 13) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 24) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 25) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 28) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject48 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 10) := (fun z => hn (Or.inl z))
    let a1 : (¬p 12) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 13) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 24) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 25) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 28) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject48 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 11) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 12) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 13) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 26) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 27) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 28) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject49 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 11) := (fun z => hn (Or.inl z))
    let a1 : (¬p 12) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 13) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 26) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 27) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 28) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject49 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 14) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 15) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 16) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 19) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 20) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 23) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject6 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 14) := (fun z => hn (Or.inl z))
    let a1 : (¬p 15) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 16) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 19) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 20) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 23) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject6 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 14) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 15) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 17) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 19) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 21) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 24) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject10 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 14) := (fun z => hn (Or.inl z))
    let a1 : (¬p 15) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 17) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 19) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 21) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 24) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject10 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 14) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 15) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 18) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 19) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 22) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 25) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject17 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 14) := (fun z => hn (Or.inl z))
    let a1 : (¬p 15) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 18) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 19) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 22) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 25) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject17 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 14) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 16) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 17) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 20) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 21) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 26) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject12 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 14) := (fun z => hn (Or.inl z))
    let a1 : (¬p 16) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 17) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 20) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 21) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 26) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject12 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 14) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 16) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 18) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 20) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 22) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 27) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject19 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 14) := (fun z => hn (Or.inl z))
    let a1 : (¬p 16) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 18) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 20) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 22) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 27) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject19 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 14) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 17) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 18) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 21) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 22) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 28) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject22 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 14) := (fun z => hn (Or.inl z))
    let a1 : (¬p 17) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 18) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 21) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 22) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 28) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject22 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 15) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 16) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 17) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 23) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 24) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 26) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject13 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 15) := (fun z => hn (Or.inl z))
    let a1 : (¬p 16) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 17) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 23) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 24) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 26) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject13 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 15) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 16) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 18) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 23) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 25) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 27) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject20 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 15) := (fun z => hn (Or.inl z))
    let a1 : (¬p 16) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 18) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 23) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 25) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 27) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject20 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 15) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 17) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 18) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 24) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 25) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 28) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject23 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 15) := (fun z => hn (Or.inl z))
    let a1 : (¬p 17) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 18) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 24) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 25) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 28) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject23 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩⟩⟩⟩

def eightCNFPart3 (p : Nat → Prop) : Prop :=
  (((((((¬p 16) ∨ (¬p 17) ∨ (¬p 18) ∨ (¬p 26) ∨ (¬p 27) ∨ (¬p 28)) ∧ ((p 16) ∨ (p 17) ∨ (p 18) ∨ (p 26) ∨ (p 27) ∨ (p 28))) ∧ (((¬p 19) ∨ (¬p 20) ∨ (¬p 21) ∨ (¬p 23) ∨ (¬p 24) ∨ (¬p 26)) ∧ (((p 19) ∨ (p 20) ∨ (p 21) ∨ (p 23) ∨ (p 24) ∨ (p 26)) ∧ ((¬p 19) ∨ (¬p 20) ∨ (¬p 22) ∨ (¬p 23) ∨ (¬p 25) ∨ (¬p 27))))) ∧ ((((p 19) ∨ (p 20) ∨ (p 22) ∨ (p 23) ∨ (p 25) ∨ (p 27)) ∧ ((¬p 19) ∨ (¬p 21) ∨ (¬p 22) ∨ (¬p 24) ∨ (¬p 25) ∨ (¬p 28))) ∧ (((p 19) ∨ (p 21) ∨ (p 22) ∨ (p 24) ∨ (p 25) ∨ (p 28)) ∧ (((¬p 20) ∨ (¬p 21) ∨ (¬p 22) ∨ (¬p 26) ∨ (¬p 27) ∨ (¬p 28)) ∧ ((p 20) ∨ (p 21) ∨ (p 22) ∨ (p 26) ∨ (p 27) ∨ (p 28)))))) ∧ (((((¬p 23) ∨ (¬p 24) ∨ (¬p 25) ∨ (¬p 26) ∨ (¬p 27) ∨ (¬p 28)) ∧ ((p 23) ∨ (p 24) ∨ (p 25) ∨ (p 26) ∨ (p 27) ∨ (p 28))) ∧ (((¬p 1) ∨ (¬p 2) ∨ (¬p 8) ∨ (p 29)) ∧ (((p 1) ∨ (p 2) ∨ (p 8) ∨ (p 30)) ∧ ((¬p 1) ∨ (¬p 3) ∨ (¬p 9) ∨ (p 31))))) ∧ ((((p 1) ∨ (p 3) ∨ (p 9) ∨ (p 32)) ∧ (((¬p 1) ∨ (¬p 4) ∨ (¬p 10) ∨ (p 33)) ∧ ((p 1) ∨ (p 4) ∨ (p 10) ∨ (p 34)))) ∧ (((¬p 1) ∨ (¬p 5) ∨ (¬p 11) ∨ (p 35)) ∧ (((p 1) ∨ (p 5) ∨ (p 11) ∨ (p 36)) ∧ ((¬p 1) ∨ (¬p 6) ∨ (¬p 12) ∨ (p 37))))))) ∧ ((((((p 1) ∨ (p 6) ∨ (p 12) ∨ (p 38)) ∧ ((¬p 1) ∨ (¬p 7) ∨ (¬p 13) ∨ (p 39))) ∧ (((p 1) ∨ (p 7) ∨ (p 13) ∨ (p 40)) ∧ (((¬p 2) ∨ (¬p 3) ∨ (¬p 14) ∨ (p 41)) ∧ ((p 2) ∨ (p 3) ∨ (p 14) ∨ (p 42))))) ∧ ((((¬p 2) ∨ (¬p 4) ∨ (¬p 15) ∨ (p 43)) ∧ (((p 2) ∨ (p 4) ∨ (p 15) ∨ (p 44)) ∧ ((¬p 2) ∨ (¬p 5) ∨ (¬p 16) ∨ (p 45)))) ∧ (((p 2) ∨ (p 5) ∨ (p 16) ∨ (p 46)) ∧ (((¬p 2) ∨ (¬p 6) ∨ (¬p 17) ∨ (p 47)) ∧ ((p 2) ∨ (p 6) ∨ (p 17) ∨ (p 48)))))) ∧ (((((¬p 2) ∨ (¬p 7) ∨ (¬p 18) ∨ (p 49)) ∧ ((p 2) ∨ (p 7) ∨ (p 18) ∨ (p 50))) ∧ (((¬p 3) ∨ (¬p 4) ∨ (¬p 19) ∨ (p 51)) ∧ (((p 3) ∨ (p 4) ∨ (p 19) ∨ (p 52)) ∧ ((¬p 3) ∨ (¬p 5) ∨ (¬p 20) ∨ (p 53))))) ∧ ((((p 3) ∨ (p 5) ∨ (p 20) ∨ (p 54)) ∧ (((¬p 3) ∨ (¬p 6) ∨ (¬p 21) ∨ (p 55)) ∧ ((p 3) ∨ (p 6) ∨ (p 21) ∨ (p 56)))) ∧ (((¬p 3) ∨ (¬p 7) ∨ (¬p 22) ∨ (p 57)) ∧ (((p 3) ∨ (p 7) ∨ (p 22) ∨ (p 58)) ∧ ((¬p 4) ∨ (¬p 5) ∨ (¬p 23) ∨ (p 59))))))))

theorem eightCNFPart3_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart3 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 16) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 17) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 18) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 26) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 27) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 28) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject24 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 16) := (fun z => hn (Or.inl z))
    let a1 : (¬p 17) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 18) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 26) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 27) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 28) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject24 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 19) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 20) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 21) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 23) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 24) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 26) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject14 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 19) := (fun z => hn (Or.inl z))
    let a1 : (¬p 20) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 21) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 23) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 24) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 26) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject14 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 19) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 20) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 22) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 23) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 25) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 27) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject7 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 19) := (fun z => hn (Or.inl z))
    let a1 : (¬p 20) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 22) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 23) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 25) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 27) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject7 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (p 19) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 21) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 22) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 24) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 25) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 28) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject3 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩))⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (¬p 19) := (fun z => hn (Or.inl z))
    let a1 : (¬p 21) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 22) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 24) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 25) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 28) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject3 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 20) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 21) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 22) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 26) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 27) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 28) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject1 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 20) := (fun z => hn (Or.inl z))
    let a1 : (¬p 21) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 22) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 26) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 27) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 28) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject1 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 23) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 24) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inl z))))
    let a2 : (p 25) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inl z)))))
    let a3 : (p 26) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a4 : (p 27) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
    let a5 : (p 28) := (Classical.byContradiction (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
    (eightReject0 e hnot) (Or.inl ⟨a0, a1, a2, a3, a4, a5⟩)), (Classical.byContradiction fun hn =>
    let a0 : (¬p 23) := (fun z => hn (Or.inl z))
    let a1 : (¬p 24) := (fun z => hn (Or.inr (Or.inl z)))
    let a2 : (¬p 25) := (fun z => hn (Or.inr (Or.inr (Or.inl z))))
    let a3 : (¬p 26) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inl z)))))
    let a4 : (¬p 27) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
    let a5 : (¬p 28) := (fun z => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
    (eightReject0 e hnot) (Or.inr ⟨a0, a1, a2, a3, a4, a5⟩))⟩, ⟨(force_and3 (e 1) (e 2) (e 8)), ⟨(force_neg_and3 (e 1) (e 2) (e 8)), (force_and3 (e 1) (e 3) (e 9))⟩⟩⟩, ⟨⟨(force_neg_and3 (e 1) (e 3) (e 9)), ⟨(force_and3 (e 1) (e 4) (e 10)), (force_neg_and3 (e 1) (e 4) (e 10))⟩⟩, ⟨(force_and3 (e 1) (e 5) (e 11)), ⟨(force_neg_and3 (e 1) (e 5) (e 11)), (force_and3 (e 1) (e 6) (e 12))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(force_neg_and3 (e 1) (e 6) (e 12)), (force_and3 (e 1) (e 7) (e 13))⟩, ⟨(force_neg_and3 (e 1) (e 7) (e 13)), ⟨(force_and3 (e 2) (e 3) (e 14)), (force_neg_and3 (e 2) (e 3) (e 14))⟩⟩⟩, ⟨⟨(force_and3 (e 2) (e 4) (e 15)), ⟨(force_neg_and3 (e 2) (e 4) (e 15)), (force_and3 (e 2) (e 5) (e 16))⟩⟩, ⟨(force_neg_and3 (e 2) (e 5) (e 16)), ⟨(force_and3 (e 2) (e 6) (e 17)), (force_neg_and3 (e 2) (e 6) (e 17))⟩⟩⟩⟩, ⟨⟨⟨(force_and3 (e 2) (e 7) (e 18)), (force_neg_and3 (e 2) (e 7) (e 18))⟩, ⟨(force_and3 (e 3) (e 4) (e 19)), ⟨(force_neg_and3 (e 3) (e 4) (e 19)), (force_and3 (e 3) (e 5) (e 20))⟩⟩⟩, ⟨⟨(force_neg_and3 (e 3) (e 5) (e 20)), ⟨(force_and3 (e 3) (e 6) (e 21)), (force_neg_and3 (e 3) (e 6) (e 21))⟩⟩, ⟨(force_and3 (e 3) (e 7) (e 22)), ⟨(force_neg_and3 (e 3) (e 7) (e 22)), (force_and3 (e 4) (e 5) (e 23))⟩⟩⟩⟩⟩⟩

def eightCNFPart4 (p : Nat → Prop) : Prop :=
  (((((((p 4) ∨ (p 5) ∨ (p 23) ∨ (p 60)) ∧ ((¬p 4) ∨ (¬p 6) ∨ (¬p 24) ∨ (p 61))) ∧ (((p 4) ∨ (p 6) ∨ (p 24) ∨ (p 62)) ∧ (((¬p 4) ∨ (¬p 7) ∨ (¬p 25) ∨ (p 63)) ∧ ((p 4) ∨ (p 7) ∨ (p 25) ∨ (p 64))))) ∧ ((((¬p 5) ∨ (¬p 6) ∨ (¬p 26) ∨ (p 65)) ∧ ((p 5) ∨ (p 6) ∨ (p 26) ∨ (p 66))) ∧ (((¬p 5) ∨ (¬p 7) ∨ (¬p 27) ∨ (p 67)) ∧ (((p 5) ∨ (p 7) ∨ (p 27) ∨ (p 68)) ∧ ((¬p 6) ∨ (¬p 7) ∨ (¬p 28) ∨ (p 69)))))) ∧ (((((p 6) ∨ (p 7) ∨ (p 28) ∨ (p 70)) ∧ ((¬p 8) ∨ (¬p 9) ∨ (¬p 14) ∨ (p 71))) ∧ (((p 8) ∨ (p 9) ∨ (p 14) ∨ (p 72)) ∧ (((¬p 8) ∨ (¬p 10) ∨ (¬p 15) ∨ (p 73)) ∧ ((p 8) ∨ (p 10) ∨ (p 15) ∨ (p 74))))) ∧ ((((¬p 8) ∨ (¬p 11) ∨ (¬p 16) ∨ (p 75)) ∧ (((p 8) ∨ (p 11) ∨ (p 16) ∨ (p 76)) ∧ ((¬p 8) ∨ (¬p 12) ∨ (¬p 17) ∨ (p 77)))) ∧ (((p 8) ∨ (p 12) ∨ (p 17) ∨ (p 78)) ∧ (((¬p 8) ∨ (¬p 13) ∨ (¬p 18) ∨ (p 79)) ∧ ((p 8) ∨ (p 13) ∨ (p 18) ∨ (p 80))))))) ∧ ((((((¬p 9) ∨ (¬p 10) ∨ (¬p 19) ∨ (p 81)) ∧ ((p 9) ∨ (p 10) ∨ (p 19) ∨ (p 82))) ∧ (((¬p 9) ∨ (¬p 11) ∨ (¬p 20) ∨ (p 83)) ∧ (((p 9) ∨ (p 11) ∨ (p 20) ∨ (p 84)) ∧ ((¬p 9) ∨ (¬p 12) ∨ (¬p 21) ∨ (p 85))))) ∧ ((((p 9) ∨ (p 12) ∨ (p 21) ∨ (p 86)) ∧ (((¬p 9) ∨ (¬p 13) ∨ (¬p 22) ∨ (p 87)) ∧ ((p 9) ∨ (p 13) ∨ (p 22) ∨ (p 88)))) ∧ (((¬p 10) ∨ (¬p 11) ∨ (¬p 23) ∨ (p 89)) ∧ (((p 10) ∨ (p 11) ∨ (p 23) ∨ (p 90)) ∧ ((¬p 10) ∨ (¬p 12) ∨ (¬p 24) ∨ (p 91)))))) ∧ (((((p 10) ∨ (p 12) ∨ (p 24) ∨ (p 92)) ∧ ((¬p 10) ∨ (¬p 13) ∨ (¬p 25) ∨ (p 93))) ∧ (((p 10) ∨ (p 13) ∨ (p 25) ∨ (p 94)) ∧ (((¬p 11) ∨ (¬p 12) ∨ (¬p 26) ∨ (p 95)) ∧ ((p 11) ∨ (p 12) ∨ (p 26) ∨ (p 96))))) ∧ ((((¬p 11) ∨ (¬p 13) ∨ (¬p 27) ∨ (p 97)) ∧ (((p 11) ∨ (p 13) ∨ (p 27) ∨ (p 98)) ∧ ((¬p 12) ∨ (¬p 13) ∨ (¬p 28) ∨ (p 99)))) ∧ (((p 12) ∨ (p 13) ∨ (p 28) ∨ (p 100)) ∧ (((¬p 14) ∨ (¬p 15) ∨ (¬p 19) ∨ (p 101)) ∧ ((p 14) ∨ (p 15) ∨ (p 19) ∨ (p 102))))))))

theorem eightCNFPart4_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart4 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(force_neg_and3 (e 4) (e 5) (e 23)), (force_and3 (e 4) (e 6) (e 24))⟩, ⟨(force_neg_and3 (e 4) (e 6) (e 24)), ⟨(force_and3 (e 4) (e 7) (e 25)), (force_neg_and3 (e 4) (e 7) (e 25))⟩⟩⟩, ⟨⟨(force_and3 (e 5) (e 6) (e 26)), (force_neg_and3 (e 5) (e 6) (e 26))⟩, ⟨(force_and3 (e 5) (e 7) (e 27)), ⟨(force_neg_and3 (e 5) (e 7) (e 27)), (force_and3 (e 6) (e 7) (e 28))⟩⟩⟩⟩, ⟨⟨⟨(force_neg_and3 (e 6) (e 7) (e 28)), (force_and3 (e 8) (e 9) (e 14))⟩, ⟨(force_neg_and3 (e 8) (e 9) (e 14)), ⟨(force_and3 (e 8) (e 10) (e 15)), (force_neg_and3 (e 8) (e 10) (e 15))⟩⟩⟩, ⟨⟨(force_and3 (e 8) (e 11) (e 16)), ⟨(force_neg_and3 (e 8) (e 11) (e 16)), (force_and3 (e 8) (e 12) (e 17))⟩⟩, ⟨(force_neg_and3 (e 8) (e 12) (e 17)), ⟨(force_and3 (e 8) (e 13) (e 18)), (force_neg_and3 (e 8) (e 13) (e 18))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(force_and3 (e 9) (e 10) (e 19)), (force_neg_and3 (e 9) (e 10) (e 19))⟩, ⟨(force_and3 (e 9) (e 11) (e 20)), ⟨(force_neg_and3 (e 9) (e 11) (e 20)), (force_and3 (e 9) (e 12) (e 21))⟩⟩⟩, ⟨⟨(force_neg_and3 (e 9) (e 12) (e 21)), ⟨(force_and3 (e 9) (e 13) (e 22)), (force_neg_and3 (e 9) (e 13) (e 22))⟩⟩, ⟨(force_and3 (e 10) (e 11) (e 23)), ⟨(force_neg_and3 (e 10) (e 11) (e 23)), (force_and3 (e 10) (e 12) (e 24))⟩⟩⟩⟩, ⟨⟨⟨(force_neg_and3 (e 10) (e 12) (e 24)), (force_and3 (e 10) (e 13) (e 25))⟩, ⟨(force_neg_and3 (e 10) (e 13) (e 25)), ⟨(force_and3 (e 11) (e 12) (e 26)), (force_neg_and3 (e 11) (e 12) (e 26))⟩⟩⟩, ⟨⟨(force_and3 (e 11) (e 13) (e 27)), ⟨(force_neg_and3 (e 11) (e 13) (e 27)), (force_and3 (e 12) (e 13) (e 28))⟩⟩, ⟨(force_neg_and3 (e 12) (e 13) (e 28)), ⟨(force_and3 (e 14) (e 15) (e 19)), (force_neg_and3 (e 14) (e 15) (e 19))⟩⟩⟩⟩⟩⟩

def eightCNFPart5 (p : Nat → Prop) : Prop :=
  (((((((¬p 14) ∨ (¬p 16) ∨ (¬p 20) ∨ (p 103)) ∧ ((p 14) ∨ (p 16) ∨ (p 20) ∨ (p 104))) ∧ (((¬p 14) ∨ (¬p 17) ∨ (¬p 21) ∨ (p 105)) ∧ (((p 14) ∨ (p 17) ∨ (p 21) ∨ (p 106)) ∧ ((¬p 14) ∨ (¬p 18) ∨ (¬p 22) ∨ (p 107))))) ∧ ((((p 14) ∨ (p 18) ∨ (p 22) ∨ (p 108)) ∧ ((¬p 15) ∨ (¬p 16) ∨ (¬p 23) ∨ (p 109))) ∧ (((p 15) ∨ (p 16) ∨ (p 23) ∨ (p 110)) ∧ (((¬p 15) ∨ (¬p 17) ∨ (¬p 24) ∨ (p 111)) ∧ ((p 15) ∨ (p 17) ∨ (p 24) ∨ (p 112)))))) ∧ (((((¬p 15) ∨ (¬p 18) ∨ (¬p 25) ∨ (p 113)) ∧ ((p 15) ∨ (p 18) ∨ (p 25) ∨ (p 114))) ∧ (((¬p 16) ∨ (¬p 17) ∨ (¬p 26) ∨ (p 115)) ∧ (((p 16) ∨ (p 17) ∨ (p 26) ∨ (p 116)) ∧ ((¬p 16) ∨ (¬p 18) ∨ (¬p 27) ∨ (p 117))))) ∧ ((((p 16) ∨ (p 18) ∨ (p 27) ∨ (p 118)) ∧ (((¬p 17) ∨ (¬p 18) ∨ (¬p 28) ∨ (p 119)) ∧ ((p 17) ∨ (p 18) ∨ (p 28) ∨ (p 120)))) ∧ (((¬p 19) ∨ (¬p 20) ∨ (¬p 23) ∨ (p 121)) ∧ (((p 19) ∨ (p 20) ∨ (p 23) ∨ (p 122)) ∧ ((¬p 19) ∨ (¬p 21) ∨ (¬p 24) ∨ (p 123))))))) ∧ ((((((p 19) ∨ (p 21) ∨ (p 24) ∨ (p 124)) ∧ ((¬p 19) ∨ (¬p 22) ∨ (¬p 25) ∨ (p 125))) ∧ (((p 19) ∨ (p 22) ∨ (p 25) ∨ (p 126)) ∧ (((¬p 20) ∨ (¬p 21) ∨ (¬p 26) ∨ (p 127)) ∧ ((p 20) ∨ (p 21) ∨ (p 26) ∨ (p 128))))) ∧ ((((¬p 20) ∨ (¬p 22) ∨ (¬p 27) ∨ (p 129)) ∧ (((p 20) ∨ (p 22) ∨ (p 27) ∨ (p 130)) ∧ ((¬p 21) ∨ (¬p 22) ∨ (¬p 28) ∨ (p 131)))) ∧ (((p 21) ∨ (p 22) ∨ (p 28) ∨ (p 132)) ∧ (((¬p 23) ∨ (¬p 24) ∨ (¬p 26) ∨ (p 133)) ∧ ((p 23) ∨ (p 24) ∨ (p 26) ∨ (p 134)))))) ∧ (((((¬p 23) ∨ (¬p 25) ∨ (¬p 27) ∨ (p 135)) ∧ ((p 23) ∨ (p 25) ∨ (p 27) ∨ (p 136))) ∧ (((¬p 24) ∨ (¬p 25) ∨ (¬p 28) ∨ (p 137)) ∧ (((p 24) ∨ (p 25) ∨ (p 28) ∨ (p 138)) ∧ ((¬p 26) ∨ (¬p 27) ∨ (¬p 28) ∨ (p 139))))) ∧ ((((p 26) ∨ (p 27) ∨ (p 28) ∨ (p 140)) ∧ (((¬p 29) ∨ (¬p 121)) ∧ ((¬p 29) ∨ (¬p 122)))) ∧ (((¬p 30) ∨ (¬p 121)) ∧ (((¬p 30) ∨ (¬p 122)) ∧ ((¬p 29) ∨ (¬p 123))))))))

theorem eightCNFPart5_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart5 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(force_and3 (e 14) (e 16) (e 20)), (force_neg_and3 (e 14) (e 16) (e 20))⟩, ⟨(force_and3 (e 14) (e 17) (e 21)), ⟨(force_neg_and3 (e 14) (e 17) (e 21)), (force_and3 (e 14) (e 18) (e 22))⟩⟩⟩, ⟨⟨(force_neg_and3 (e 14) (e 18) (e 22)), (force_and3 (e 15) (e 16) (e 23))⟩, ⟨(force_neg_and3 (e 15) (e 16) (e 23)), ⟨(force_and3 (e 15) (e 17) (e 24)), (force_neg_and3 (e 15) (e 17) (e 24))⟩⟩⟩⟩, ⟨⟨⟨(force_and3 (e 15) (e 18) (e 25)), (force_neg_and3 (e 15) (e 18) (e 25))⟩, ⟨(force_and3 (e 16) (e 17) (e 26)), ⟨(force_neg_and3 (e 16) (e 17) (e 26)), (force_and3 (e 16) (e 18) (e 27))⟩⟩⟩, ⟨⟨(force_neg_and3 (e 16) (e 18) (e 27)), ⟨(force_and3 (e 17) (e 18) (e 28)), (force_neg_and3 (e 17) (e 18) (e 28))⟩⟩, ⟨(force_and3 (e 19) (e 20) (e 23)), ⟨(force_neg_and3 (e 19) (e 20) (e 23)), (force_and3 (e 19) (e 21) (e 24))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(force_neg_and3 (e 19) (e 21) (e 24)), (force_and3 (e 19) (e 22) (e 25))⟩, ⟨(force_neg_and3 (e 19) (e 22) (e 25)), ⟨(force_and3 (e 20) (e 21) (e 26)), (force_neg_and3 (e 20) (e 21) (e 26))⟩⟩⟩, ⟨⟨(force_and3 (e 20) (e 22) (e 27)), ⟨(force_neg_and3 (e 20) (e 22) (e 27)), (force_and3 (e 21) (e 22) (e 28))⟩⟩, ⟨(force_neg_and3 (e 21) (e 22) (e 28)), ⟨(force_and3 (e 23) (e 24) (e 26)), (force_neg_and3 (e 23) (e 24) (e 26))⟩⟩⟩⟩, ⟨⟨⟨(force_and3 (e 23) (e 25) (e 27)), (force_neg_and3 (e 23) (e 25) (e 27))⟩, ⟨(force_and3 (e 24) (e 25) (e 28)), ⟨(force_neg_and3 (e 24) (e 25) (e 28)), (force_and3 (e 26) (e 27) (e 28))⟩⟩⟩, ⟨⟨(force_neg_and3 (e 26) (e 27) (e 28)), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 29) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 121) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject52 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 29) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 122) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject52 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 30) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 121) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject52 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 30) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 122) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject52 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 29) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 123) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject54 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart6 (p : Nat → Prop) : Prop :=
  (((((((¬p 29) ∨ (¬p 124)) ∧ ((¬p 30) ∨ (¬p 123))) ∧ (((¬p 30) ∨ (¬p 124)) ∧ (((¬p 29) ∨ (¬p 125)) ∧ ((¬p 29) ∨ (¬p 126))))) ∧ ((((¬p 30) ∨ (¬p 125)) ∧ ((¬p 30) ∨ (¬p 126))) ∧ (((¬p 29) ∨ (¬p 127)) ∧ (((¬p 29) ∨ (¬p 128)) ∧ ((¬p 30) ∨ (¬p 127)))))) ∧ (((((¬p 30) ∨ (¬p 128)) ∧ ((¬p 29) ∨ (¬p 129))) ∧ (((¬p 29) ∨ (¬p 130)) ∧ (((¬p 30) ∨ (¬p 129)) ∧ ((¬p 30) ∨ (¬p 130))))) ∧ ((((¬p 29) ∨ (¬p 131)) ∧ (((¬p 29) ∨ (¬p 132)) ∧ ((¬p 30) ∨ (¬p 131)))) ∧ (((¬p 30) ∨ (¬p 132)) ∧ (((¬p 29) ∨ (¬p 133)) ∧ ((¬p 29) ∨ (¬p 134))))))) ∧ ((((((¬p 30) ∨ (¬p 133)) ∧ ((¬p 30) ∨ (¬p 134))) ∧ (((¬p 29) ∨ (¬p 135)) ∧ (((¬p 29) ∨ (¬p 136)) ∧ ((¬p 30) ∨ (¬p 135))))) ∧ ((((¬p 30) ∨ (¬p 136)) ∧ (((¬p 29) ∨ (¬p 137)) ∧ ((¬p 29) ∨ (¬p 138)))) ∧ (((¬p 30) ∨ (¬p 137)) ∧ (((¬p 30) ∨ (¬p 138)) ∧ ((¬p 29) ∨ (¬p 139)))))) ∧ (((((¬p 29) ∨ (¬p 140)) ∧ ((¬p 30) ∨ (¬p 139))) ∧ (((¬p 30) ∨ (¬p 140)) ∧ (((¬p 31) ∨ (¬p 109)) ∧ ((¬p 31) ∨ (¬p 110))))) ∧ ((((¬p 32) ∨ (¬p 109)) ∧ (((¬p 32) ∨ (¬p 110)) ∧ ((¬p 31) ∨ (¬p 111)))) ∧ (((¬p 31) ∨ (¬p 112)) ∧ (((¬p 32) ∨ (¬p 111)) ∧ ((¬p 32) ∨ (¬p 112))))))))

theorem eightCNFPart6_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart6 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 29) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 124) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject54 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 30) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 123) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject54 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 30) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 124) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject54 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 29) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 125) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject57 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 29) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 126) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject57 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 30) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 125) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject57 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 30) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 126) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject57 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 29) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 127) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject55 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 29) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 128) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject55 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 30) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 127) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject55 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 30) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 128) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject55 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 29) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 129) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject58 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 29) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 130) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject58 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 30) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 129) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject58 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 30) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 130) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject58 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 29) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 131) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject59 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 29) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 132) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject59 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 30) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 131) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject59 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 30) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 132) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject59 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 29) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 133) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject56 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 29) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 134) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject56 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 30) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 133) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject56 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 30) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 134) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject56 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 29) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 135) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject53 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 29) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 136) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject53 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 30) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 135) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject53 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 30) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 136) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject53 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 29) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 137) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject51 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 29) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 138) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject51 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 30) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 137) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject51 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 30) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 138) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject51 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 29) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 139) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject50 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 29) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 140) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject50 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 30) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 139) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject50 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 30) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 140) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject50 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 31) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 109) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject87 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 31) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 110) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject87 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 32) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 109) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject87 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 32) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 110) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject87 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 31) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 111) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject89 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 31) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 112) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject89 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 32) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 111) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject89 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 32) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 112) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject89 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart7 (p : Nat → Prop) : Prop :=
  (((((((¬p 31) ∨ (¬p 113)) ∧ ((¬p 31) ∨ (¬p 114))) ∧ (((¬p 32) ∨ (¬p 113)) ∧ (((¬p 32) ∨ (¬p 114)) ∧ ((¬p 31) ∨ (¬p 115))))) ∧ ((((¬p 31) ∨ (¬p 116)) ∧ ((¬p 32) ∨ (¬p 115))) ∧ (((¬p 32) ∨ (¬p 116)) ∧ (((¬p 31) ∨ (¬p 117)) ∧ ((¬p 31) ∨ (¬p 118)))))) ∧ (((((¬p 32) ∨ (¬p 117)) ∧ ((¬p 32) ∨ (¬p 118))) ∧ (((¬p 31) ∨ (¬p 119)) ∧ (((¬p 31) ∨ (¬p 120)) ∧ ((¬p 32) ∨ (¬p 119))))) ∧ ((((¬p 32) ∨ (¬p 120)) ∧ (((¬p 31) ∨ (¬p 133)) ∧ ((¬p 31) ∨ (¬p 134)))) ∧ (((¬p 32) ∨ (¬p 133)) ∧ (((¬p 32) ∨ (¬p 134)) ∧ ((¬p 31) ∨ (¬p 135))))))) ∧ ((((((¬p 31) ∨ (¬p 136)) ∧ ((¬p 32) ∨ (¬p 135))) ∧ (((¬p 32) ∨ (¬p 136)) ∧ (((¬p 31) ∨ (¬p 137)) ∧ ((¬p 31) ∨ (¬p 138))))) ∧ ((((¬p 32) ∨ (¬p 137)) ∧ (((¬p 32) ∨ (¬p 138)) ∧ ((¬p 31) ∨ (¬p 139)))) ∧ (((¬p 31) ∨ (¬p 140)) ∧ (((¬p 32) ∨ (¬p 139)) ∧ ((¬p 32) ∨ (¬p 140)))))) ∧ (((((¬p 33) ∨ (¬p 103)) ∧ ((¬p 33) ∨ (¬p 104))) ∧ (((¬p 34) ∨ (¬p 103)) ∧ (((¬p 34) ∨ (¬p 104)) ∧ ((¬p 33) ∨ (¬p 105))))) ∧ ((((¬p 33) ∨ (¬p 106)) ∧ (((¬p 34) ∨ (¬p 105)) ∧ ((¬p 34) ∨ (¬p 106)))) ∧ (((¬p 33) ∨ (¬p 107)) ∧ (((¬p 33) ∨ (¬p 108)) ∧ ((¬p 34) ∨ (¬p 107))))))))

theorem eightCNFPart7_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart7 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 31) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 113) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject92 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 31) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 114) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject92 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 32) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 113) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject92 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 32) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 114) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject92 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 31) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 115) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject90 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 31) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 116) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject90 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 32) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 115) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject90 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 32) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 116) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject90 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 31) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 117) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject93 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 31) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 118) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject93 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 32) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 117) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject93 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 32) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 118) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject93 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 31) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 119) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject94 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 31) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 120) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject94 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 32) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 119) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject94 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 32) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 120) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject94 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 31) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 133) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject91 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 31) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 134) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject91 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 32) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 133) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject91 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 32) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 134) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject91 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 31) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 135) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject88 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 31) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 136) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject88 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 32) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 135) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject88 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 32) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 136) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject88 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 31) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 137) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject86 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 31) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 138) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject86 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 32) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 137) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject86 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 32) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 138) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject86 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 31) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 139) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject85 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 31) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 140) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject85 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 32) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 139) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject85 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 32) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 140) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject85 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 33) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 103) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject135 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 33) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 104) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject135 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 34) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 103) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject135 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 34) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 104) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject135 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 33) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 105) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject137 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 33) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 106) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject137 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 34) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 105) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject137 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 34) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 106) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject137 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 33) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 107) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject140 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 33) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 108) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject140 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 34) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 107) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject140 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart8 (p : Nat → Prop) : Prop :=
  (((((((¬p 34) ∨ (¬p 108)) ∧ ((¬p 33) ∨ (¬p 115))) ∧ (((¬p 33) ∨ (¬p 116)) ∧ (((¬p 34) ∨ (¬p 115)) ∧ ((¬p 34) ∨ (¬p 116))))) ∧ ((((¬p 33) ∨ (¬p 117)) ∧ ((¬p 33) ∨ (¬p 118))) ∧ (((¬p 34) ∨ (¬p 117)) ∧ (((¬p 34) ∨ (¬p 118)) ∧ ((¬p 33) ∨ (¬p 119)))))) ∧ (((((¬p 33) ∨ (¬p 120)) ∧ ((¬p 34) ∨ (¬p 119))) ∧ (((¬p 34) ∨ (¬p 120)) ∧ (((¬p 33) ∨ (¬p 127)) ∧ ((¬p 33) ∨ (¬p 128))))) ∧ ((((¬p 34) ∨ (¬p 127)) ∧ (((¬p 34) ∨ (¬p 128)) ∧ ((¬p 33) ∨ (¬p 129)))) ∧ (((¬p 33) ∨ (¬p 130)) ∧ (((¬p 34) ∨ (¬p 129)) ∧ ((¬p 34) ∨ (¬p 130))))))) ∧ ((((((¬p 33) ∨ (¬p 131)) ∧ ((¬p 33) ∨ (¬p 132))) ∧ (((¬p 34) ∨ (¬p 131)) ∧ (((¬p 34) ∨ (¬p 132)) ∧ ((¬p 33) ∨ (¬p 139))))) ∧ ((((¬p 33) ∨ (¬p 140)) ∧ ((¬p 34) ∨ (¬p 139))) ∧ (((¬p 34) ∨ (¬p 140)) ∧ (((¬p 35) ∨ (¬p 101)) ∧ ((¬p 35) ∨ (¬p 102)))))) ∧ (((((¬p 36) ∨ (¬p 101)) ∧ ((¬p 36) ∨ (¬p 102))) ∧ (((¬p 35) ∨ (¬p 105)) ∧ (((¬p 35) ∨ (¬p 106)) ∧ ((¬p 36) ∨ (¬p 105))))) ∧ ((((¬p 36) ∨ (¬p 106)) ∧ (((¬p 35) ∨ (¬p 107)) ∧ ((¬p 35) ∨ (¬p 108)))) ∧ (((¬p 36) ∨ (¬p 107)) ∧ (((¬p 36) ∨ (¬p 108)) ∧ ((¬p 35) ∨ (¬p 111))))))))

theorem eightCNFPart8_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart8 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 34) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 108) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject140 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 33) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 115) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject138 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 33) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 116) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject138 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 34) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 115) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject138 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 34) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 116) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject138 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 33) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 117) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject141 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 33) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 118) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject141 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 34) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 117) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject141 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 34) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 118) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject141 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 33) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 119) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject142 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 33) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 120) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject142 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 34) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 119) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject142 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 34) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 120) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject142 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 33) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 127) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject139 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 33) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 128) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject139 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 34) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 127) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject139 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 34) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 128) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject139 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 33) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 129) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject136 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 33) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 130) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject136 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 34) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 129) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject136 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 34) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 130) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject136 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 33) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 131) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject134 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 33) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 132) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject134 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 34) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 131) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject134 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 34) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 132) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject134 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 33) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 139) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject133 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 33) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 140) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject133 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 34) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 139) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject133 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 34) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 140) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject133 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 35) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 101) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject199 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 35) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 102) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject199 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 36) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 101) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject199 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 36) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 102) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject199 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 35) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 105) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject201 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 35) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 106) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject201 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 36) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 105) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject201 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 36) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 106) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject201 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 35) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 107) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject204 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 35) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 108) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject204 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 36) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 107) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject204 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 36) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 108) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject204 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 35) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 111) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject202 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart9 (p : Nat → Prop) : Prop :=
  (((((((¬p 35) ∨ (¬p 112)) ∧ ((¬p 36) ∨ (¬p 111))) ∧ (((¬p 36) ∨ (¬p 112)) ∧ (((¬p 35) ∨ (¬p 113)) ∧ ((¬p 35) ∨ (¬p 114))))) ∧ ((((¬p 36) ∨ (¬p 113)) ∧ ((¬p 36) ∨ (¬p 114))) ∧ (((¬p 35) ∨ (¬p 119)) ∧ (((¬p 35) ∨ (¬p 120)) ∧ ((¬p 36) ∨ (¬p 119)))))) ∧ (((((¬p 36) ∨ (¬p 120)) ∧ ((¬p 35) ∨ (¬p 123))) ∧ (((¬p 35) ∨ (¬p 124)) ∧ (((¬p 36) ∨ (¬p 123)) ∧ ((¬p 36) ∨ (¬p 124))))) ∧ ((((¬p 35) ∨ (¬p 125)) ∧ (((¬p 35) ∨ (¬p 126)) ∧ ((¬p 36) ∨ (¬p 125)))) ∧ (((¬p 36) ∨ (¬p 126)) ∧ (((¬p 35) ∨ (¬p 131)) ∧ ((¬p 35) ∨ (¬p 132))))))) ∧ ((((((¬p 36) ∨ (¬p 131)) ∧ ((¬p 36) ∨ (¬p 132))) ∧ (((¬p 35) ∨ (¬p 137)) ∧ (((¬p 35) ∨ (¬p 138)) ∧ ((¬p 36) ∨ (¬p 137))))) ∧ ((((¬p 36) ∨ (¬p 138)) ∧ (((¬p 37) ∨ (¬p 101)) ∧ ((¬p 37) ∨ (¬p 102)))) ∧ (((¬p 38) ∨ (¬p 101)) ∧ (((¬p 38) ∨ (¬p 102)) ∧ ((¬p 37) ∨ (¬p 103)))))) ∧ (((((¬p 37) ∨ (¬p 104)) ∧ ((¬p 38) ∨ (¬p 103))) ∧ (((¬p 38) ∨ (¬p 104)) ∧ (((¬p 37) ∨ (¬p 107)) ∧ ((¬p 37) ∨ (¬p 108))))) ∧ ((((¬p 38) ∨ (¬p 107)) ∧ (((¬p 38) ∨ (¬p 108)) ∧ ((¬p 37) ∨ (¬p 109)))) ∧ (((¬p 37) ∨ (¬p 110)) ∧ (((¬p 38) ∨ (¬p 109)) ∧ ((¬p 38) ∨ (¬p 110))))))))

theorem eightCNFPart9_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart9 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 35) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 112) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject202 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 36) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 111) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject202 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 36) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 112) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject202 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 35) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 113) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject205 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 35) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 114) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject205 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 36) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 113) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject205 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 36) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 114) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject205 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 35) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 119) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject206 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 35) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 120) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject206 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 36) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 119) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject206 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 36) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 120) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject206 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 35) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 123) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject203 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 35) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 124) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject203 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 36) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 123) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject203 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 36) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 124) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject203 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 35) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 125) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject200 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 35) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 126) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject200 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 36) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 125) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject200 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 36) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 126) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject200 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 35) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 131) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject198 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 35) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 132) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject198 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 36) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 131) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject198 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 36) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 132) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject198 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 35) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 137) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject197 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 35) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 138) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject197 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 36) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 137) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject197 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 36) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 138) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject197 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 37) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 101) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject282 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 37) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 102) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject282 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 38) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 101) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject282 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 38) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 102) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject282 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 37) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 103) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject284 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 37) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 104) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject284 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 38) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 103) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject284 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 38) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 104) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject284 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 37) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 107) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject287 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 37) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 108) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject287 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 38) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 107) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject287 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 38) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 108) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject287 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 37) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 109) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject285 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 37) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 110) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject285 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 38) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 109) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject285 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 38) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 110) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject285 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart10 (p : Nat → Prop) : Prop :=
  (((((((¬p 37) ∨ (¬p 113)) ∧ ((¬p 37) ∨ (¬p 114))) ∧ (((¬p 38) ∨ (¬p 113)) ∧ (((¬p 38) ∨ (¬p 114)) ∧ ((¬p 37) ∨ (¬p 117))))) ∧ ((((¬p 37) ∨ (¬p 118)) ∧ ((¬p 38) ∨ (¬p 117))) ∧ (((¬p 38) ∨ (¬p 118)) ∧ (((¬p 37) ∨ (¬p 121)) ∧ ((¬p 37) ∨ (¬p 122)))))) ∧ (((((¬p 38) ∨ (¬p 121)) ∧ ((¬p 38) ∨ (¬p 122))) ∧ (((¬p 37) ∨ (¬p 125)) ∧ (((¬p 37) ∨ (¬p 126)) ∧ ((¬p 38) ∨ (¬p 125))))) ∧ ((((¬p 38) ∨ (¬p 126)) ∧ (((¬p 37) ∨ (¬p 129)) ∧ ((¬p 37) ∨ (¬p 130)))) ∧ (((¬p 38) ∨ (¬p 129)) ∧ (((¬p 38) ∨ (¬p 130)) ∧ ((¬p 37) ∨ (¬p 135))))))) ∧ ((((((¬p 37) ∨ (¬p 136)) ∧ ((¬p 38) ∨ (¬p 135))) ∧ (((¬p 38) ∨ (¬p 136)) ∧ (((¬p 39) ∨ (¬p 101)) ∧ ((¬p 39) ∨ (¬p 102))))) ∧ ((((¬p 40) ∨ (¬p 101)) ∧ (((¬p 40) ∨ (¬p 102)) ∧ ((¬p 39) ∨ (¬p 103)))) ∧ (((¬p 39) ∨ (¬p 104)) ∧ (((¬p 40) ∨ (¬p 103)) ∧ ((¬p 40) ∨ (¬p 104)))))) ∧ (((((¬p 39) ∨ (¬p 105)) ∧ ((¬p 39) ∨ (¬p 106))) ∧ (((¬p 40) ∨ (¬p 105)) ∧ (((¬p 40) ∨ (¬p 106)) ∧ ((¬p 39) ∨ (¬p 109))))) ∧ ((((¬p 39) ∨ (¬p 110)) ∧ (((¬p 40) ∨ (¬p 109)) ∧ ((¬p 40) ∨ (¬p 110)))) ∧ (((¬p 39) ∨ (¬p 111)) ∧ (((¬p 39) ∨ (¬p 112)) ∧ ((¬p 40) ∨ (¬p 111))))))))

theorem eightCNFPart10_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart10 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 37) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 113) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject288 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 37) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 114) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject288 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 38) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 113) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject288 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 38) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 114) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject288 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 37) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 117) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject289 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 37) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 118) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject289 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 38) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 117) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject289 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 38) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 118) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject289 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 37) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 121) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject286 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 37) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 122) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject286 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 38) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 121) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject286 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 38) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 122) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject286 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 37) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 125) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject283 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 37) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 126) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject283 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 38) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 125) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject283 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 38) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 126) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject283 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 37) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 129) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject281 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 37) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 130) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject281 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 38) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 129) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject281 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 38) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 130) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject281 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 37) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 135) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject280 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 37) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 136) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject280 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 38) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 135) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject280 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 38) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 136) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject280 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 39) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 101) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject387 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 39) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 102) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject387 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 40) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 101) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject387 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 40) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 102) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject387 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 39) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 103) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject389 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 39) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 104) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject389 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 40) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 103) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject389 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 40) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 104) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject389 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 39) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 105) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject392 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 39) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 106) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject392 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 40) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 105) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject392 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 40) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 106) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject392 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 39) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 109) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject390 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 39) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 110) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject390 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 40) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 109) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject390 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 40) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 110) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject390 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 39) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 111) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject393 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 39) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 112) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject393 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 40) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 111) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject393 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart11 (p : Nat → Prop) : Prop :=
  (((((((¬p 40) ∨ (¬p 112)) ∧ ((¬p 39) ∨ (¬p 115))) ∧ (((¬p 39) ∨ (¬p 116)) ∧ (((¬p 40) ∨ (¬p 115)) ∧ ((¬p 40) ∨ (¬p 116))))) ∧ ((((¬p 39) ∨ (¬p 121)) ∧ ((¬p 39) ∨ (¬p 122))) ∧ (((¬p 40) ∨ (¬p 121)) ∧ (((¬p 40) ∨ (¬p 122)) ∧ ((¬p 39) ∨ (¬p 123)))))) ∧ (((((¬p 39) ∨ (¬p 124)) ∧ ((¬p 40) ∨ (¬p 123))) ∧ (((¬p 40) ∨ (¬p 124)) ∧ (((¬p 39) ∨ (¬p 127)) ∧ ((¬p 39) ∨ (¬p 128))))) ∧ ((((¬p 40) ∨ (¬p 127)) ∧ (((¬p 40) ∨ (¬p 128)) ∧ ((¬p 39) ∨ (¬p 133)))) ∧ (((¬p 39) ∨ (¬p 134)) ∧ (((¬p 40) ∨ (¬p 133)) ∧ ((¬p 40) ∨ (¬p 134))))))) ∧ ((((((¬p 41) ∨ (¬p 89)) ∧ ((¬p 41) ∨ (¬p 90))) ∧ (((¬p 42) ∨ (¬p 89)) ∧ (((¬p 42) ∨ (¬p 90)) ∧ ((¬p 41) ∨ (¬p 91))))) ∧ ((((¬p 41) ∨ (¬p 92)) ∧ (((¬p 42) ∨ (¬p 91)) ∧ ((¬p 42) ∨ (¬p 92)))) ∧ (((¬p 41) ∨ (¬p 93)) ∧ (((¬p 41) ∨ (¬p 94)) ∧ ((¬p 42) ∨ (¬p 93)))))) ∧ (((((¬p 42) ∨ (¬p 94)) ∧ ((¬p 41) ∨ (¬p 95))) ∧ (((¬p 41) ∨ (¬p 96)) ∧ (((¬p 42) ∨ (¬p 95)) ∧ ((¬p 42) ∨ (¬p 96))))) ∧ ((((¬p 41) ∨ (¬p 97)) ∧ (((¬p 41) ∨ (¬p 98)) ∧ ((¬p 42) ∨ (¬p 97)))) ∧ (((¬p 42) ∨ (¬p 98)) ∧ (((¬p 41) ∨ (¬p 99)) ∧ ((¬p 41) ∨ (¬p 100))))))))

theorem eightCNFPart11_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart11 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 40) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 112) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject393 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 39) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 115) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject394 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 39) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 116) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject394 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 40) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 115) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject394 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 40) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 116) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject394 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 39) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 121) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject391 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 39) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 122) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject391 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 40) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 121) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject391 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 40) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 122) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject391 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 39) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 123) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject388 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 39) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 124) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject388 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 40) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 123) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject388 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 40) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 124) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject388 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 39) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 127) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject386 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 39) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 128) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject386 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 40) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 127) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject386 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 40) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 128) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject386 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 39) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 133) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject385 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 39) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 134) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject385 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 40) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 133) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject385 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 40) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 134) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject385 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 41) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 89) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject97 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 41) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 90) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject97 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 42) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 89) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject97 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 42) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 90) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject97 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 41) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 91) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject99 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 41) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 92) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject99 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 42) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 91) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject99 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 42) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 92) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject99 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 41) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 93) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject102 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 41) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 94) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject102 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 42) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 93) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject102 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 42) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 94) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject102 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 41) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 95) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject100 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 41) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 96) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject100 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 42) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 95) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject100 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 42) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 96) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject100 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 41) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 97) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject103 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 41) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 98) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject103 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 42) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 97) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject103 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 42) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 98) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject103 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 41) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 99) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject104 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 41) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 100) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject104 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart12 (p : Nat → Prop) : Prop :=
  (((((((¬p 42) ∨ (¬p 99)) ∧ ((¬p 42) ∨ (¬p 100))) ∧ (((¬p 41) ∨ (¬p 133)) ∧ (((¬p 41) ∨ (¬p 134)) ∧ ((¬p 42) ∨ (¬p 133))))) ∧ ((((¬p 42) ∨ (¬p 134)) ∧ ((¬p 41) ∨ (¬p 135))) ∧ (((¬p 41) ∨ (¬p 136)) ∧ (((¬p 42) ∨ (¬p 135)) ∧ ((¬p 42) ∨ (¬p 136)))))) ∧ (((((¬p 41) ∨ (¬p 137)) ∧ ((¬p 41) ∨ (¬p 138))) ∧ (((¬p 42) ∨ (¬p 137)) ∧ (((¬p 42) ∨ (¬p 138)) ∧ ((¬p 41) ∨ (¬p 139))))) ∧ ((((¬p 41) ∨ (¬p 140)) ∧ (((¬p 42) ∨ (¬p 139)) ∧ ((¬p 42) ∨ (¬p 140)))) ∧ (((¬p 43) ∨ (¬p 83)) ∧ (((¬p 43) ∨ (¬p 84)) ∧ ((¬p 44) ∨ (¬p 83))))))) ∧ ((((((¬p 44) ∨ (¬p 84)) ∧ ((¬p 43) ∨ (¬p 85))) ∧ (((¬p 43) ∨ (¬p 86)) ∧ (((¬p 44) ∨ (¬p 85)) ∧ ((¬p 44) ∨ (¬p 86))))) ∧ ((((¬p 43) ∨ (¬p 87)) ∧ (((¬p 43) ∨ (¬p 88)) ∧ ((¬p 44) ∨ (¬p 87)))) ∧ (((¬p 44) ∨ (¬p 88)) ∧ (((¬p 43) ∨ (¬p 95)) ∧ ((¬p 43) ∨ (¬p 96)))))) ∧ (((((¬p 44) ∨ (¬p 95)) ∧ ((¬p 44) ∨ (¬p 96))) ∧ (((¬p 43) ∨ (¬p 97)) ∧ (((¬p 43) ∨ (¬p 98)) ∧ ((¬p 44) ∨ (¬p 97))))) ∧ ((((¬p 44) ∨ (¬p 98)) ∧ (((¬p 43) ∨ (¬p 99)) ∧ ((¬p 43) ∨ (¬p 100)))) ∧ (((¬p 44) ∨ (¬p 99)) ∧ (((¬p 44) ∨ (¬p 100)) ∧ ((¬p 43) ∨ (¬p 127))))))))

theorem eightCNFPart12_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart12 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 42) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 99) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject104 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 42) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 100) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject104 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 41) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 133) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject101 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 41) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 134) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject101 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 42) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 133) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject101 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 42) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 134) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject101 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 41) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 135) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject98 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 41) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 136) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject98 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 42) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 135) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject98 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 42) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 136) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject98 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 41) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 137) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject96 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 41) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 138) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject96 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 42) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 137) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject96 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 42) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 138) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject96 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 41) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 139) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject95 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 41) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 140) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject95 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 42) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 139) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject95 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 42) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 140) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject95 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 43) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 83) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject145 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 43) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 84) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject145 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 44) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 83) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject145 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 44) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 84) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject145 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 43) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 85) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject147 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 43) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 86) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject147 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 44) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 85) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject147 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 44) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 86) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject147 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 43) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 87) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject150 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 43) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 88) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject150 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 44) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 87) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject150 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 44) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 88) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject150 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 43) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 95) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject148 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 43) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 96) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject148 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 44) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 95) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject148 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 44) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 96) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject148 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 43) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 97) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject151 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 43) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 98) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject151 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 44) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 97) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject151 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 44) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 98) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject151 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 43) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 99) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject152 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 43) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 100) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject152 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 44) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 99) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject152 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 44) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 100) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject152 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 43) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 127) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject149 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart13 (p : Nat → Prop) : Prop :=
  (((((((¬p 43) ∨ (¬p 128)) ∧ ((¬p 44) ∨ (¬p 127))) ∧ (((¬p 44) ∨ (¬p 128)) ∧ (((¬p 43) ∨ (¬p 129)) ∧ ((¬p 43) ∨ (¬p 130))))) ∧ ((((¬p 44) ∨ (¬p 129)) ∧ ((¬p 44) ∨ (¬p 130))) ∧ (((¬p 43) ∨ (¬p 131)) ∧ (((¬p 43) ∨ (¬p 132)) ∧ ((¬p 44) ∨ (¬p 131)))))) ∧ (((((¬p 44) ∨ (¬p 132)) ∧ ((¬p 43) ∨ (¬p 139))) ∧ (((¬p 43) ∨ (¬p 140)) ∧ (((¬p 44) ∨ (¬p 139)) ∧ ((¬p 44) ∨ (¬p 140))))) ∧ ((((¬p 45) ∨ (¬p 81)) ∧ (((¬p 45) ∨ (¬p 82)) ∧ ((¬p 46) ∨ (¬p 81)))) ∧ (((¬p 46) ∨ (¬p 82)) ∧ (((¬p 45) ∨ (¬p 85)) ∧ ((¬p 45) ∨ (¬p 86))))))) ∧ ((((((¬p 46) ∨ (¬p 85)) ∧ ((¬p 46) ∨ (¬p 86))) ∧ (((¬p 45) ∨ (¬p 87)) ∧ (((¬p 45) ∨ (¬p 88)) ∧ ((¬p 46) ∨ (¬p 87))))) ∧ ((((¬p 46) ∨ (¬p 88)) ∧ (((¬p 45) ∨ (¬p 91)) ∧ ((¬p 45) ∨ (¬p 92)))) ∧ (((¬p 46) ∨ (¬p 91)) ∧ (((¬p 46) ∨ (¬p 92)) ∧ ((¬p 45) ∨ (¬p 93)))))) ∧ (((((¬p 45) ∨ (¬p 94)) ∧ ((¬p 46) ∨ (¬p 93))) ∧ (((¬p 46) ∨ (¬p 94)) ∧ (((¬p 45) ∨ (¬p 99)) ∧ ((¬p 45) ∨ (¬p 100))))) ∧ ((((¬p 46) ∨ (¬p 99)) ∧ (((¬p 46) ∨ (¬p 100)) ∧ ((¬p 45) ∨ (¬p 123)))) ∧ (((¬p 45) ∨ (¬p 124)) ∧ (((¬p 46) ∨ (¬p 123)) ∧ ((¬p 46) ∨ (¬p 124))))))))

theorem eightCNFPart13_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart13 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 43) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 128) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject149 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 44) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 127) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject149 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 44) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 128) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject149 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 43) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 129) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject146 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 43) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 130) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject146 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 44) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 129) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject146 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 44) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 130) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject146 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 43) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 131) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject144 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 43) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 132) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject144 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 44) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 131) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject144 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 44) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 132) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject144 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 43) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 139) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject143 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 43) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 140) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject143 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 44) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 139) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject143 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 44) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 140) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject143 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 45) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 81) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject209 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 45) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 82) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject209 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 46) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 81) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject209 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 46) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 82) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject209 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 45) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 85) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject211 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 45) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 86) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject211 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 46) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 85) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject211 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 46) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 86) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject211 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 45) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 87) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject214 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 45) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 88) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject214 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 46) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 87) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject214 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 46) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 88) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject214 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 45) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 91) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject212 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 45) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 92) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject212 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 46) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 91) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject212 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 46) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 92) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject212 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 45) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 93) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject215 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 45) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 94) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject215 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 46) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 93) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject215 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 46) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 94) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject215 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 45) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 99) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject216 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 45) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 100) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject216 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 46) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 99) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject216 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 46) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 100) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject216 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 45) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 123) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject213 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 45) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 124) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject213 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 46) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 123) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject213 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 46) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 124) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject213 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart14 (p : Nat → Prop) : Prop :=
  (((((((¬p 45) ∨ (¬p 125)) ∧ ((¬p 45) ∨ (¬p 126))) ∧ (((¬p 46) ∨ (¬p 125)) ∧ (((¬p 46) ∨ (¬p 126)) ∧ ((¬p 45) ∨ (¬p 131))))) ∧ ((((¬p 45) ∨ (¬p 132)) ∧ ((¬p 46) ∨ (¬p 131))) ∧ (((¬p 46) ∨ (¬p 132)) ∧ (((¬p 45) ∨ (¬p 137)) ∧ ((¬p 45) ∨ (¬p 138)))))) ∧ (((((¬p 46) ∨ (¬p 137)) ∧ ((¬p 46) ∨ (¬p 138))) ∧ (((¬p 47) ∨ (¬p 81)) ∧ (((¬p 47) ∨ (¬p 82)) ∧ ((¬p 48) ∨ (¬p 81))))) ∧ ((((¬p 48) ∨ (¬p 82)) ∧ (((¬p 47) ∨ (¬p 83)) ∧ ((¬p 47) ∨ (¬p 84)))) ∧ (((¬p 48) ∨ (¬p 83)) ∧ (((¬p 48) ∨ (¬p 84)) ∧ ((¬p 47) ∨ (¬p 87))))))) ∧ ((((((¬p 47) ∨ (¬p 88)) ∧ ((¬p 48) ∨ (¬p 87))) ∧ (((¬p 48) ∨ (¬p 88)) ∧ (((¬p 47) ∨ (¬p 89)) ∧ ((¬p 47) ∨ (¬p 90))))) ∧ ((((¬p 48) ∨ (¬p 89)) ∧ (((¬p 48) ∨ (¬p 90)) ∧ ((¬p 47) ∨ (¬p 93)))) ∧ (((¬p 47) ∨ (¬p 94)) ∧ (((¬p 48) ∨ (¬p 93)) ∧ ((¬p 48) ∨ (¬p 94)))))) ∧ (((((¬p 47) ∨ (¬p 97)) ∧ ((¬p 47) ∨ (¬p 98))) ∧ (((¬p 48) ∨ (¬p 97)) ∧ (((¬p 48) ∨ (¬p 98)) ∧ ((¬p 47) ∨ (¬p 121))))) ∧ ((((¬p 47) ∨ (¬p 122)) ∧ (((¬p 48) ∨ (¬p 121)) ∧ ((¬p 48) ∨ (¬p 122)))) ∧ (((¬p 47) ∨ (¬p 125)) ∧ (((¬p 47) ∨ (¬p 126)) ∧ ((¬p 48) ∨ (¬p 125))))))))

theorem eightCNFPart14_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart14 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 45) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 125) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject210 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 45) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 126) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject210 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 46) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 125) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject210 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 46) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 126) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject210 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 45) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 131) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject208 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 45) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 132) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject208 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 46) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 131) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject208 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 46) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 132) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject208 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 45) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 137) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject207 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 45) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 138) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject207 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 46) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 137) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject207 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 46) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 138) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject207 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 47) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 81) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject292 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 47) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 82) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject292 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 48) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 81) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject292 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 48) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 82) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject292 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 47) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 83) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject294 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 47) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 84) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject294 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 48) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 83) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject294 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 48) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 84) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject294 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 47) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 87) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject297 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 47) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 88) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject297 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 48) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 87) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject297 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 48) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 88) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject297 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 47) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 89) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject295 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 47) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 90) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject295 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 48) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 89) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject295 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 48) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 90) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject295 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 47) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 93) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject298 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 47) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 94) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject298 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 48) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 93) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject298 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 48) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 94) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject298 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 47) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 97) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject299 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 47) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 98) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject299 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 48) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 97) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject299 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 48) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 98) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject299 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 47) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 121) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject296 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 47) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 122) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject296 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 48) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 121) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject296 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 48) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 122) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject296 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 47) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 125) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject293 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 47) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 126) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject293 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 48) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 125) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject293 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart15 (p : Nat → Prop) : Prop :=
  (((((((¬p 48) ∨ (¬p 126)) ∧ ((¬p 47) ∨ (¬p 129))) ∧ (((¬p 47) ∨ (¬p 130)) ∧ (((¬p 48) ∨ (¬p 129)) ∧ ((¬p 48) ∨ (¬p 130))))) ∧ ((((¬p 47) ∨ (¬p 135)) ∧ ((¬p 47) ∨ (¬p 136))) ∧ (((¬p 48) ∨ (¬p 135)) ∧ (((¬p 48) ∨ (¬p 136)) ∧ ((¬p 49) ∨ (¬p 81)))))) ∧ (((((¬p 49) ∨ (¬p 82)) ∧ ((¬p 50) ∨ (¬p 81))) ∧ (((¬p 50) ∨ (¬p 82)) ∧ (((¬p 49) ∨ (¬p 83)) ∧ ((¬p 49) ∨ (¬p 84))))) ∧ ((((¬p 50) ∨ (¬p 83)) ∧ (((¬p 50) ∨ (¬p 84)) ∧ ((¬p 49) ∨ (¬p 85)))) ∧ (((¬p 49) ∨ (¬p 86)) ∧ (((¬p 50) ∨ (¬p 85)) ∧ ((¬p 50) ∨ (¬p 86))))))) ∧ ((((((¬p 49) ∨ (¬p 89)) ∧ ((¬p 49) ∨ (¬p 90))) ∧ (((¬p 50) ∨ (¬p 89)) ∧ (((¬p 50) ∨ (¬p 90)) ∧ ((¬p 49) ∨ (¬p 91))))) ∧ ((((¬p 49) ∨ (¬p 92)) ∧ (((¬p 50) ∨ (¬p 91)) ∧ ((¬p 50) ∨ (¬p 92)))) ∧ (((¬p 49) ∨ (¬p 95)) ∧ (((¬p 49) ∨ (¬p 96)) ∧ ((¬p 50) ∨ (¬p 95)))))) ∧ (((((¬p 50) ∨ (¬p 96)) ∧ ((¬p 49) ∨ (¬p 121))) ∧ (((¬p 49) ∨ (¬p 122)) ∧ (((¬p 50) ∨ (¬p 121)) ∧ ((¬p 50) ∨ (¬p 122))))) ∧ ((((¬p 49) ∨ (¬p 123)) ∧ (((¬p 49) ∨ (¬p 124)) ∧ ((¬p 50) ∨ (¬p 123)))) ∧ (((¬p 50) ∨ (¬p 124)) ∧ (((¬p 49) ∨ (¬p 127)) ∧ ((¬p 49) ∨ (¬p 128))))))))

theorem eightCNFPart15_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart15 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 48) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 126) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject293 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 47) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 129) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject291 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 47) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 130) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject291 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 48) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 129) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject291 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 48) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 130) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject291 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 47) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 135) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject290 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 47) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 136) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject290 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 48) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 135) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject290 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 48) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 136) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject290 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 49) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 81) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject397 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 49) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 82) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject397 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 50) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 81) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject397 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 50) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 82) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject397 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 49) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 83) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject399 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 49) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 84) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject399 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 50) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 83) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject399 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 50) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 84) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject399 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 49) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 85) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject402 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 49) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 86) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject402 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 50) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 85) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject402 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 50) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 86) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject402 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 49) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 89) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject400 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 49) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 90) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject400 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 50) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 89) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject400 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 50) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 90) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject400 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 49) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 91) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject403 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 49) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 92) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject403 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 50) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 91) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject403 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 50) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 92) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject403 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 49) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 95) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject404 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 49) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 96) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject404 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 50) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 95) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject404 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 50) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 96) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject404 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 49) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 121) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject401 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 49) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 122) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject401 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 50) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 121) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject401 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 50) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 122) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject401 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 49) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 123) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject398 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 49) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 124) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject398 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 50) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 123) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject398 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 50) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 124) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject398 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 49) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 127) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject396 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 49) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 128) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject396 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart16 (p : Nat → Prop) : Prop :=
  (((((((¬p 50) ∨ (¬p 127)) ∧ ((¬p 50) ∨ (¬p 128))) ∧ (((¬p 49) ∨ (¬p 133)) ∧ (((¬p 49) ∨ (¬p 134)) ∧ ((¬p 50) ∨ (¬p 133))))) ∧ ((((¬p 50) ∨ (¬p 134)) ∧ ((¬p 51) ∨ (¬p 75))) ∧ (((¬p 51) ∨ (¬p 76)) ∧ (((¬p 52) ∨ (¬p 75)) ∧ ((¬p 52) ∨ (¬p 76)))))) ∧ (((((¬p 51) ∨ (¬p 77)) ∧ ((¬p 51) ∨ (¬p 78))) ∧ (((¬p 52) ∨ (¬p 77)) ∧ (((¬p 52) ∨ (¬p 78)) ∧ ((¬p 51) ∨ (¬p 79))))) ∧ ((((¬p 51) ∨ (¬p 80)) ∧ (((¬p 52) ∨ (¬p 79)) ∧ ((¬p 52) ∨ (¬p 80)))) ∧ (((¬p 51) ∨ (¬p 95)) ∧ (((¬p 51) ∨ (¬p 96)) ∧ ((¬p 52) ∨ (¬p 95))))))) ∧ ((((((¬p 52) ∨ (¬p 96)) ∧ ((¬p 51) ∨ (¬p 97))) ∧ (((¬p 51) ∨ (¬p 98)) ∧ (((¬p 52) ∨ (¬p 97)) ∧ ((¬p 52) ∨ (¬p 98))))) ∧ ((((¬p 51) ∨ (¬p 99)) ∧ ((¬p 51) ∨ (¬p 100))) ∧ (((¬p 52) ∨ (¬p 99)) ∧ (((¬p 52) ∨ (¬p 100)) ∧ ((¬p 51) ∨ (¬p 115)))))) ∧ (((((¬p 51) ∨ (¬p 116)) ∧ ((¬p 52) ∨ (¬p 115))) ∧ (((¬p 52) ∨ (¬p 116)) ∧ (((¬p 51) ∨ (¬p 117)) ∧ ((¬p 51) ∨ (¬p 118))))) ∧ ((((¬p 52) ∨ (¬p 117)) ∧ (((¬p 52) ∨ (¬p 118)) ∧ ((¬p 51) ∨ (¬p 119)))) ∧ (((¬p 51) ∨ (¬p 120)) ∧ (((¬p 52) ∨ (¬p 119)) ∧ ((¬p 52) ∨ (¬p 120))))))))

theorem eightCNFPart16_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart16 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 50) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 127) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject396 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 50) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 128) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject396 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 49) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 133) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject395 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 49) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 134) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject395 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 50) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 133) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject395 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 50) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 134) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject395 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 51) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 75) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject158 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 51) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 76) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject158 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 52) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 75) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject158 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 52) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 76) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject158 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 51) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 77) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject160 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 51) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 78) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject160 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 52) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 77) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject160 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 52) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 78) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject160 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 51) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 79) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject163 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 51) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 80) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject163 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 52) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 79) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject163 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 52) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 80) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject163 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 51) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 95) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject161 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 51) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 96) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject161 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 52) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 95) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject161 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 52) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 96) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject161 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 51) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 97) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject164 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 51) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 98) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject164 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 52) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 97) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject164 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 52) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 98) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject164 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 51) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 99) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject165 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 51) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 100) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject165 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 52) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 99) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject165 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 52) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 100) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject165 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 51) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 115) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject162 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 51) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 116) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject162 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 52) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 115) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject162 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 52) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 116) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject162 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 51) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 117) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject159 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 51) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 118) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject159 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 52) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 117) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject159 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 52) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 118) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject159 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 51) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 119) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject157 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 51) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 120) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject157 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 52) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 119) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject157 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 52) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 120) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject157 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart17 (p : Nat → Prop) : Prop :=
  (((((((¬p 51) ∨ (¬p 139)) ∧ ((¬p 51) ∨ (¬p 140))) ∧ (((¬p 52) ∨ (¬p 139)) ∧ (((¬p 52) ∨ (¬p 140)) ∧ ((¬p 53) ∨ (¬p 73))))) ∧ ((((¬p 53) ∨ (¬p 74)) ∧ ((¬p 54) ∨ (¬p 73))) ∧ (((¬p 54) ∨ (¬p 74)) ∧ (((¬p 53) ∨ (¬p 77)) ∧ ((¬p 53) ∨ (¬p 78)))))) ∧ (((((¬p 54) ∨ (¬p 77)) ∧ ((¬p 54) ∨ (¬p 78))) ∧ (((¬p 53) ∨ (¬p 79)) ∧ (((¬p 53) ∨ (¬p 80)) ∧ ((¬p 54) ∨ (¬p 79))))) ∧ ((((¬p 54) ∨ (¬p 80)) ∧ (((¬p 53) ∨ (¬p 91)) ∧ ((¬p 53) ∨ (¬p 92)))) ∧ (((¬p 54) ∨ (¬p 91)) ∧ (((¬p 54) ∨ (¬p 92)) ∧ ((¬p 53) ∨ (¬p 93))))))) ∧ ((((((¬p 53) ∨ (¬p 94)) ∧ ((¬p 54) ∨ (¬p 93))) ∧ (((¬p 54) ∨ (¬p 94)) ∧ (((¬p 53) ∨ (¬p 99)) ∧ ((¬p 53) ∨ (¬p 100))))) ∧ ((((¬p 54) ∨ (¬p 99)) ∧ (((¬p 54) ∨ (¬p 100)) ∧ ((¬p 53) ∨ (¬p 111)))) ∧ (((¬p 53) ∨ (¬p 112)) ∧ (((¬p 54) ∨ (¬p 111)) ∧ ((¬p 54) ∨ (¬p 112)))))) ∧ (((((¬p 53) ∨ (¬p 113)) ∧ ((¬p 53) ∨ (¬p 114))) ∧ (((¬p 54) ∨ (¬p 113)) ∧ (((¬p 54) ∨ (¬p 114)) ∧ ((¬p 53) ∨ (¬p 119))))) ∧ ((((¬p 53) ∨ (¬p 120)) ∧ (((¬p 54) ∨ (¬p 119)) ∧ ((¬p 54) ∨ (¬p 120)))) ∧ (((¬p 53) ∨ (¬p 137)) ∧ (((¬p 53) ∨ (¬p 138)) ∧ ((¬p 54) ∨ (¬p 137))))))))

theorem eightCNFPart17_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart17 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 51) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 139) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject156 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 51) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 140) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject156 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 52) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 139) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject156 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 52) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 140) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject156 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 53) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 73) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject222 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 53) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 74) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject222 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 54) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 73) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject222 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 54) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 74) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject222 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 53) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 77) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject224 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 53) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 78) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject224 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 54) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 77) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject224 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 54) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 78) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject224 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 53) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 79) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject227 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 53) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 80) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject227 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 54) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 79) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject227 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 54) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 80) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject227 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 53) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 91) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject225 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 53) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 92) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject225 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 54) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 91) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject225 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 54) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 92) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject225 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 53) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 93) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject228 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 53) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 94) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject228 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 54) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 93) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject228 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 54) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 94) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject228 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 53) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 99) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject229 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 53) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 100) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject229 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 54) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 99) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject229 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 54) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 100) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject229 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 53) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 111) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject226 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 53) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 112) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject226 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 54) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 111) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject226 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 54) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 112) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject226 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 53) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 113) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject223 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 53) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 114) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject223 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 54) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 113) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject223 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 54) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 114) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject223 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 53) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 119) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject221 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 53) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 120) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject221 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 54) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 119) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject221 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 54) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 120) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject221 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 53) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 137) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject220 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 53) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 138) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject220 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 54) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 137) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject220 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart18 (p : Nat → Prop) : Prop :=
  (((((((¬p 54) ∨ (¬p 138)) ∧ ((¬p 55) ∨ (¬p 73))) ∧ (((¬p 55) ∨ (¬p 74)) ∧ (((¬p 56) ∨ (¬p 73)) ∧ ((¬p 56) ∨ (¬p 74))))) ∧ ((((¬p 55) ∨ (¬p 75)) ∧ ((¬p 55) ∨ (¬p 76))) ∧ (((¬p 56) ∨ (¬p 75)) ∧ (((¬p 56) ∨ (¬p 76)) ∧ ((¬p 55) ∨ (¬p 79)))))) ∧ (((((¬p 55) ∨ (¬p 80)) ∧ ((¬p 56) ∨ (¬p 79))) ∧ (((¬p 56) ∨ (¬p 80)) ∧ (((¬p 55) ∨ (¬p 89)) ∧ ((¬p 55) ∨ (¬p 90))))) ∧ ((((¬p 56) ∨ (¬p 89)) ∧ (((¬p 56) ∨ (¬p 90)) ∧ ((¬p 55) ∨ (¬p 93)))) ∧ (((¬p 55) ∨ (¬p 94)) ∧ (((¬p 56) ∨ (¬p 93)) ∧ ((¬p 56) ∨ (¬p 94))))))) ∧ ((((((¬p 55) ∨ (¬p 97)) ∧ ((¬p 55) ∨ (¬p 98))) ∧ (((¬p 56) ∨ (¬p 97)) ∧ (((¬p 56) ∨ (¬p 98)) ∧ ((¬p 55) ∨ (¬p 109))))) ∧ ((((¬p 55) ∨ (¬p 110)) ∧ (((¬p 56) ∨ (¬p 109)) ∧ ((¬p 56) ∨ (¬p 110)))) ∧ (((¬p 55) ∨ (¬p 113)) ∧ (((¬p 55) ∨ (¬p 114)) ∧ ((¬p 56) ∨ (¬p 113)))))) ∧ (((((¬p 56) ∨ (¬p 114)) ∧ ((¬p 55) ∨ (¬p 117))) ∧ (((¬p 55) ∨ (¬p 118)) ∧ (((¬p 56) ∨ (¬p 117)) ∧ ((¬p 56) ∨ (¬p 118))))) ∧ ((((¬p 55) ∨ (¬p 135)) ∧ (((¬p 55) ∨ (¬p 136)) ∧ ((¬p 56) ∨ (¬p 135)))) ∧ (((¬p 56) ∨ (¬p 136)) ∧ (((¬p 57) ∨ (¬p 73)) ∧ ((¬p 57) ∨ (¬p 74))))))))

theorem eightCNFPart18_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart18 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 54) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 138) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject220 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 55) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 73) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject305 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 55) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 74) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject305 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 56) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 73) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject305 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 56) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 74) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject305 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 55) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 75) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject307 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 55) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 76) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject307 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 56) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 75) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject307 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 56) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 76) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject307 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 55) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 79) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject310 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 55) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 80) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject310 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 56) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 79) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject310 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 56) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 80) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject310 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 55) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 89) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject308 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 55) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 90) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject308 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 56) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 89) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject308 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 56) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 90) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject308 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 55) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 93) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject311 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 55) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 94) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject311 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 56) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 93) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject311 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 56) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 94) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject311 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 55) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 97) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject312 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 55) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 98) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject312 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 56) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 97) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject312 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 56) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 98) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject312 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 55) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 109) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject309 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 55) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 110) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject309 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 56) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 109) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject309 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 56) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 110) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject309 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 55) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 113) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject306 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 55) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 114) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject306 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 56) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 113) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject306 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 56) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 114) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject306 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 55) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 117) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject304 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 55) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 118) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject304 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 56) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 117) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject304 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 56) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 118) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject304 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 55) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 135) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject303 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 55) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 136) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject303 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 56) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 135) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject303 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 56) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 136) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject303 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 57) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 73) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject410 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 57) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 74) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject410 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart19 (p : Nat → Prop) : Prop :=
  (((((((¬p 58) ∨ (¬p 73)) ∧ ((¬p 58) ∨ (¬p 74))) ∧ (((¬p 57) ∨ (¬p 75)) ∧ (((¬p 57) ∨ (¬p 76)) ∧ ((¬p 58) ∨ (¬p 75))))) ∧ ((((¬p 58) ∨ (¬p 76)) ∧ ((¬p 57) ∨ (¬p 77))) ∧ (((¬p 57) ∨ (¬p 78)) ∧ (((¬p 58) ∨ (¬p 77)) ∧ ((¬p 58) ∨ (¬p 78)))))) ∧ (((((¬p 57) ∨ (¬p 89)) ∧ ((¬p 57) ∨ (¬p 90))) ∧ (((¬p 58) ∨ (¬p 89)) ∧ (((¬p 58) ∨ (¬p 90)) ∧ ((¬p 57) ∨ (¬p 91))))) ∧ ((((¬p 57) ∨ (¬p 92)) ∧ (((¬p 58) ∨ (¬p 91)) ∧ ((¬p 58) ∨ (¬p 92)))) ∧ (((¬p 57) ∨ (¬p 95)) ∧ (((¬p 57) ∨ (¬p 96)) ∧ ((¬p 58) ∨ (¬p 95))))))) ∧ ((((((¬p 58) ∨ (¬p 96)) ∧ ((¬p 57) ∨ (¬p 109))) ∧ (((¬p 57) ∨ (¬p 110)) ∧ (((¬p 58) ∨ (¬p 109)) ∧ ((¬p 58) ∨ (¬p 110))))) ∧ ((((¬p 57) ∨ (¬p 111)) ∧ (((¬p 57) ∨ (¬p 112)) ∧ ((¬p 58) ∨ (¬p 111)))) ∧ (((¬p 58) ∨ (¬p 112)) ∧ (((¬p 57) ∨ (¬p 115)) ∧ ((¬p 57) ∨ (¬p 116)))))) ∧ (((((¬p 58) ∨ (¬p 115)) ∧ ((¬p 58) ∨ (¬p 116))) ∧ (((¬p 57) ∨ (¬p 133)) ∧ (((¬p 57) ∨ (¬p 134)) ∧ ((¬p 58) ∨ (¬p 133))))) ∧ ((((¬p 58) ∨ (¬p 134)) ∧ (((¬p 59) ∨ (¬p 71)) ∧ ((¬p 59) ∨ (¬p 72)))) ∧ (((¬p 60) ∨ (¬p 71)) ∧ (((¬p 60) ∨ (¬p 72)) ∧ ((¬p 59) ∨ (¬p 77))))))))

theorem eightCNFPart19_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart19 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 58) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 73) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject410 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 58) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 74) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject410 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 57) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 75) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject412 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 57) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 76) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject412 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 58) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 75) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject412 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 58) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 76) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject412 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 57) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 77) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject415 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 57) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 78) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject415 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 58) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 77) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject415 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 58) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 78) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject415 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 57) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 89) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject413 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 57) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 90) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject413 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 58) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 89) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject413 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 58) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 90) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject413 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 57) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 91) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject416 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 57) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 92) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject416 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 58) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 91) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject416 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 58) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 92) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject416 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 57) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 95) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject417 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 57) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 96) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject417 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 58) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 95) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject417 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 58) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 96) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject417 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 57) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 109) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject414 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 57) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 110) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject414 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 58) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 109) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject414 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 58) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 110) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject414 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 57) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 111) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject411 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 57) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 112) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject411 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 58) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 111) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject411 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 58) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 112) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject411 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 57) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 115) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject409 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 57) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 116) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject409 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 58) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 115) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject409 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 58) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 116) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject409 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 57) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 133) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject408 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 57) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 134) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject408 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 58) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 133) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject408 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 58) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 134) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject408 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 59) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 71) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject238 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 59) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 72) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject238 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 60) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 71) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject238 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 60) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 72) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject238 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 59) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 77) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject240 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart20 (p : Nat → Prop) : Prop :=
  (((((((¬p 59) ∨ (¬p 78)) ∧ ((¬p 60) ∨ (¬p 77))) ∧ (((¬p 60) ∨ (¬p 78)) ∧ (((¬p 59) ∨ (¬p 79)) ∧ ((¬p 59) ∨ (¬p 80))))) ∧ ((((¬p 60) ∨ (¬p 79)) ∧ ((¬p 60) ∨ (¬p 80))) ∧ (((¬p 59) ∨ (¬p 85)) ∧ (((¬p 59) ∨ (¬p 86)) ∧ ((¬p 60) ∨ (¬p 85)))))) ∧ (((((¬p 60) ∨ (¬p 86)) ∧ ((¬p 59) ∨ (¬p 87))) ∧ (((¬p 59) ∨ (¬p 88)) ∧ (((¬p 60) ∨ (¬p 87)) ∧ ((¬p 60) ∨ (¬p 88))))) ∧ ((((¬p 59) ∨ (¬p 99)) ∧ (((¬p 59) ∨ (¬p 100)) ∧ ((¬p 60) ∨ (¬p 99)))) ∧ (((¬p 60) ∨ (¬p 100)) ∧ (((¬p 59) ∨ (¬p 105)) ∧ ((¬p 59) ∨ (¬p 106))))))) ∧ ((((((¬p 60) ∨ (¬p 105)) ∧ ((¬p 60) ∨ (¬p 106))) ∧ (((¬p 59) ∨ (¬p 107)) ∧ (((¬p 59) ∨ (¬p 108)) ∧ ((¬p 60) ∨ (¬p 107))))) ∧ ((((¬p 60) ∨ (¬p 108)) ∧ (((¬p 59) ∨ (¬p 119)) ∧ ((¬p 59) ∨ (¬p 120)))) ∧ (((¬p 60) ∨ (¬p 119)) ∧ (((¬p 60) ∨ (¬p 120)) ∧ ((¬p 59) ∨ (¬p 131)))))) ∧ (((((¬p 59) ∨ (¬p 132)) ∧ ((¬p 60) ∨ (¬p 131))) ∧ (((¬p 60) ∨ (¬p 132)) ∧ (((¬p 61) ∨ (¬p 71)) ∧ ((¬p 61) ∨ (¬p 72))))) ∧ ((((¬p 62) ∨ (¬p 71)) ∧ (((¬p 62) ∨ (¬p 72)) ∧ ((¬p 61) ∨ (¬p 75)))) ∧ (((¬p 61) ∨ (¬p 76)) ∧ (((¬p 62) ∨ (¬p 75)) ∧ ((¬p 62) ∨ (¬p 76))))))))

theorem eightCNFPart20_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart20 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 59) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 78) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject240 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 60) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 77) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject240 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 60) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 78) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject240 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 59) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 79) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject243 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 59) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 80) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject243 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 60) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 79) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject243 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 60) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 80) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject243 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 59) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 85) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject241 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 59) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 86) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject241 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 60) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 85) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject241 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 60) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 86) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject241 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 59) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 87) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject244 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 59) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 88) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject244 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 60) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 87) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject244 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 60) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 88) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject244 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 59) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 99) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject245 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 59) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 100) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject245 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 60) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 99) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject245 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 60) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 100) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject245 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 59) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 105) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject242 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 59) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 106) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject242 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 60) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 105) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject242 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 60) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 106) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject242 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 59) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 107) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject239 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 59) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 108) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject239 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 60) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 107) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject239 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 60) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 108) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject239 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 59) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 119) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject237 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 59) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 120) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject237 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 60) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 119) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject237 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 60) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 120) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject237 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 59) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 131) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject236 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 59) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 132) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject236 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 60) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 131) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject236 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 60) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 132) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject236 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 61) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 71) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject321 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 61) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 72) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject321 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 62) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 71) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject321 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 62) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 72) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject321 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 61) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 75) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject323 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 61) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 76) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject323 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 62) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 75) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject323 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 62) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 76) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject323 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart21 (p : Nat → Prop) : Prop :=
  (((((((¬p 61) ∨ (¬p 79)) ∧ ((¬p 61) ∨ (¬p 80))) ∧ (((¬p 62) ∨ (¬p 79)) ∧ (((¬p 62) ∨ (¬p 80)) ∧ ((¬p 61) ∨ (¬p 83))))) ∧ ((((¬p 61) ∨ (¬p 84)) ∧ ((¬p 62) ∨ (¬p 83))) ∧ (((¬p 62) ∨ (¬p 84)) ∧ (((¬p 61) ∨ (¬p 87)) ∧ ((¬p 61) ∨ (¬p 88)))))) ∧ (((((¬p 62) ∨ (¬p 87)) ∧ ((¬p 62) ∨ (¬p 88))) ∧ (((¬p 61) ∨ (¬p 97)) ∧ (((¬p 61) ∨ (¬p 98)) ∧ ((¬p 62) ∨ (¬p 97))))) ∧ ((((¬p 62) ∨ (¬p 98)) ∧ (((¬p 61) ∨ (¬p 103)) ∧ ((¬p 61) ∨ (¬p 104)))) ∧ (((¬p 62) ∨ (¬p 103)) ∧ (((¬p 62) ∨ (¬p 104)) ∧ ((¬p 61) ∨ (¬p 107))))))) ∧ ((((((¬p 61) ∨ (¬p 108)) ∧ ((¬p 62) ∨ (¬p 107))) ∧ (((¬p 62) ∨ (¬p 108)) ∧ (((¬p 61) ∨ (¬p 117)) ∧ ((¬p 61) ∨ (¬p 118))))) ∧ ((((¬p 62) ∨ (¬p 117)) ∧ (((¬p 62) ∨ (¬p 118)) ∧ ((¬p 61) ∨ (¬p 129)))) ∧ (((¬p 61) ∨ (¬p 130)) ∧ (((¬p 62) ∨ (¬p 129)) ∧ ((¬p 62) ∨ (¬p 130)))))) ∧ (((((¬p 63) ∨ (¬p 71)) ∧ ((¬p 63) ∨ (¬p 72))) ∧ (((¬p 64) ∨ (¬p 71)) ∧ (((¬p 64) ∨ (¬p 72)) ∧ ((¬p 63) ∨ (¬p 75))))) ∧ ((((¬p 63) ∨ (¬p 76)) ∧ (((¬p 64) ∨ (¬p 75)) ∧ ((¬p 64) ∨ (¬p 76)))) ∧ (((¬p 63) ∨ (¬p 77)) ∧ (((¬p 63) ∨ (¬p 78)) ∧ ((¬p 64) ∨ (¬p 77))))))))

theorem eightCNFPart21_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart21 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 61) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 79) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject326 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 61) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 80) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject326 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 62) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 79) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject326 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 62) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 80) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject326 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 61) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 83) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject324 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 61) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 84) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject324 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 62) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 83) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject324 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 62) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 84) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject324 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 61) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 87) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject327 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 61) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 88) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject327 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 62) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 87) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject327 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 62) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 88) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject327 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 61) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 97) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject328 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 61) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 98) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject328 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 62) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 97) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject328 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 62) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 98) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject328 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 61) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 103) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject325 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 61) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 104) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject325 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 62) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 103) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject325 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 62) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 104) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject325 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 61) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 107) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject322 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 61) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 108) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject322 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 62) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 107) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject322 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 62) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 108) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject322 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 61) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 117) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject320 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 61) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 118) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject320 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 62) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 117) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject320 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 62) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 118) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject320 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 61) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 129) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject319 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 61) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 130) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject319 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 62) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 129) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject319 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 62) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 130) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject319 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 63) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 71) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject426 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 63) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 72) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject426 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 64) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 71) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject426 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 64) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 72) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject426 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 63) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 75) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject428 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 63) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 76) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject428 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 64) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 75) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject428 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 64) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 76) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject428 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 63) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 77) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject431 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 63) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 78) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject431 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 64) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 77) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject431 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart22 (p : Nat → Prop) : Prop :=
  (((((((¬p 64) ∨ (¬p 78)) ∧ ((¬p 63) ∨ (¬p 83))) ∧ (((¬p 63) ∨ (¬p 84)) ∧ (((¬p 64) ∨ (¬p 83)) ∧ ((¬p 64) ∨ (¬p 84))))) ∧ ((((¬p 63) ∨ (¬p 85)) ∧ ((¬p 63) ∨ (¬p 86))) ∧ (((¬p 64) ∨ (¬p 85)) ∧ (((¬p 64) ∨ (¬p 86)) ∧ ((¬p 63) ∨ (¬p 95)))))) ∧ (((((¬p 63) ∨ (¬p 96)) ∧ ((¬p 64) ∨ (¬p 95))) ∧ (((¬p 64) ∨ (¬p 96)) ∧ (((¬p 63) ∨ (¬p 103)) ∧ ((¬p 63) ∨ (¬p 104))))) ∧ ((((¬p 64) ∨ (¬p 103)) ∧ (((¬p 64) ∨ (¬p 104)) ∧ ((¬p 63) ∨ (¬p 105)))) ∧ (((¬p 63) ∨ (¬p 106)) ∧ (((¬p 64) ∨ (¬p 105)) ∧ ((¬p 64) ∨ (¬p 106))))))) ∧ ((((((¬p 63) ∨ (¬p 115)) ∧ ((¬p 63) ∨ (¬p 116))) ∧ (((¬p 64) ∨ (¬p 115)) ∧ (((¬p 64) ∨ (¬p 116)) ∧ ((¬p 63) ∨ (¬p 127))))) ∧ ((((¬p 63) ∨ (¬p 128)) ∧ (((¬p 64) ∨ (¬p 127)) ∧ ((¬p 64) ∨ (¬p 128)))) ∧ (((¬p 65) ∨ (¬p 71)) ∧ (((¬p 65) ∨ (¬p 72)) ∧ ((¬p 66) ∨ (¬p 71)))))) ∧ (((((¬p 66) ∨ (¬p 72)) ∧ ((¬p 65) ∨ (¬p 73))) ∧ (((¬p 65) ∨ (¬p 74)) ∧ (((¬p 66) ∨ (¬p 73)) ∧ ((¬p 66) ∨ (¬p 74))))) ∧ ((((¬p 65) ∨ (¬p 79)) ∧ (((¬p 65) ∨ (¬p 80)) ∧ ((¬p 66) ∨ (¬p 79)))) ∧ (((¬p 66) ∨ (¬p 80)) ∧ (((¬p 65) ∨ (¬p 81)) ∧ ((¬p 65) ∨ (¬p 82))))))))

theorem eightCNFPart22_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart22 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 64) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 78) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject431 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 63) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 83) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject429 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 63) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 84) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject429 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 64) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 83) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject429 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 64) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 84) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject429 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 63) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 85) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject432 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 63) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 86) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject432 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 64) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 85) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject432 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 64) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 86) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject432 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 63) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 95) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject433 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 63) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 96) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject433 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 64) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 95) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject433 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 64) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 96) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject433 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 63) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 103) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject430 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 63) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 104) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject430 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 64) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 103) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject430 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 64) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 104) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject430 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 63) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 105) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject427 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 63) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 106) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject427 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 64) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 105) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject427 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 64) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 106) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject427 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 63) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 115) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject425 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 63) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 116) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject425 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 64) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 115) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject425 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 64) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 116) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject425 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 63) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 127) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject424 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 63) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 128) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject424 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 64) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 127) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject424 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 64) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 128) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject424 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 65) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 71) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject340 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 65) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 72) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject340 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 66) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 71) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject340 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 66) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 72) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject340 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 65) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 73) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject342 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 65) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 74) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject342 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 66) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 73) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject342 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 66) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 74) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject342 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 65) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 79) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject345 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 65) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 80) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject345 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 66) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 79) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject345 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 66) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 80) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject345 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 65) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 81) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject343 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 65) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 82) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject343 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart23 (p : Nat → Prop) : Prop :=
  (((((((¬p 66) ∨ (¬p 81)) ∧ ((¬p 66) ∨ (¬p 82))) ∧ (((¬p 65) ∨ (¬p 87)) ∧ (((¬p 65) ∨ (¬p 88)) ∧ ((¬p 66) ∨ (¬p 87))))) ∧ ((((¬p 66) ∨ (¬p 88)) ∧ ((¬p 65) ∨ (¬p 93))) ∧ (((¬p 65) ∨ (¬p 94)) ∧ (((¬p 66) ∨ (¬p 93)) ∧ ((¬p 66) ∨ (¬p 94)))))) ∧ (((((¬p 65) ∨ (¬p 101)) ∧ ((¬p 65) ∨ (¬p 102))) ∧ (((¬p 66) ∨ (¬p 101)) ∧ (((¬p 66) ∨ (¬p 102)) ∧ ((¬p 65) ∨ (¬p 107))))) ∧ ((((¬p 65) ∨ (¬p 108)) ∧ (((¬p 66) ∨ (¬p 107)) ∧ ((¬p 66) ∨ (¬p 108)))) ∧ (((¬p 65) ∨ (¬p 113)) ∧ (((¬p 65) ∨ (¬p 114)) ∧ ((¬p 66) ∨ (¬p 113))))))) ∧ ((((((¬p 66) ∨ (¬p 114)) ∧ ((¬p 65) ∨ (¬p 125))) ∧ (((¬p 65) ∨ (¬p 126)) ∧ (((¬p 66) ∨ (¬p 125)) ∧ ((¬p 66) ∨ (¬p 126))))) ∧ ((((¬p 67) ∨ (¬p 71)) ∧ (((¬p 67) ∨ (¬p 72)) ∧ ((¬p 68) ∨ (¬p 71)))) ∧ (((¬p 68) ∨ (¬p 72)) ∧ (((¬p 67) ∨ (¬p 73)) ∧ ((¬p 67) ∨ (¬p 74)))))) ∧ (((((¬p 68) ∨ (¬p 73)) ∧ ((¬p 68) ∨ (¬p 74))) ∧ (((¬p 67) ∨ (¬p 77)) ∧ (((¬p 67) ∨ (¬p 78)) ∧ ((¬p 68) ∨ (¬p 77))))) ∧ ((((¬p 68) ∨ (¬p 78)) ∧ (((¬p 67) ∨ (¬p 81)) ∧ ((¬p 67) ∨ (¬p 82)))) ∧ (((¬p 68) ∨ (¬p 81)) ∧ (((¬p 68) ∨ (¬p 82)) ∧ ((¬p 67) ∨ (¬p 85))))))))

theorem eightCNFPart23_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart23 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 66) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 81) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject343 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 66) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 82) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject343 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 65) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 87) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject346 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 65) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 88) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject346 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 66) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 87) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject346 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 66) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 88) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject346 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 65) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 93) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject347 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 65) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 94) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject347 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 66) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 93) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject347 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 66) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 94) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject347 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 65) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 101) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject344 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 65) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 102) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject344 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 66) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 101) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject344 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 66) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 102) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject344 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 65) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 107) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject341 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 65) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 108) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject341 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 66) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 107) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject341 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 66) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 108) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject341 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 65) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 113) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject339 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 65) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 114) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject339 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 66) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 113) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject339 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 66) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 114) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject339 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 65) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 125) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject338 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 65) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 126) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject338 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 66) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 125) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject338 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 66) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 126) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject338 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 67) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 71) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject445 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 67) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 72) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject445 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 68) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 71) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject445 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 68) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 72) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject445 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 67) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 73) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject447 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 67) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 74) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject447 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 68) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 73) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject447 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 68) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 74) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject447 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 67) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 77) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject450 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 67) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 78) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject450 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 68) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 77) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject450 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 68) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 78) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject450 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 67) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 81) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject448 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 67) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 82) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject448 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 68) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 81) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject448 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 68) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 82) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject448 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 67) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 85) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject451 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart24 (p : Nat → Prop) : Prop :=
  (((((((¬p 67) ∨ (¬p 86)) ∧ ((¬p 68) ∨ (¬p 85))) ∧ (((¬p 68) ∨ (¬p 86)) ∧ (((¬p 67) ∨ (¬p 91)) ∧ ((¬p 67) ∨ (¬p 92))))) ∧ ((((¬p 68) ∨ (¬p 91)) ∧ ((¬p 68) ∨ (¬p 92))) ∧ (((¬p 67) ∨ (¬p 101)) ∧ (((¬p 67) ∨ (¬p 102)) ∧ ((¬p 68) ∨ (¬p 101)))))) ∧ (((((¬p 68) ∨ (¬p 102)) ∧ ((¬p 67) ∨ (¬p 105))) ∧ (((¬p 67) ∨ (¬p 106)) ∧ (((¬p 68) ∨ (¬p 105)) ∧ ((¬p 68) ∨ (¬p 106))))) ∧ ((((¬p 67) ∨ (¬p 111)) ∧ (((¬p 67) ∨ (¬p 112)) ∧ ((¬p 68) ∨ (¬p 111)))) ∧ (((¬p 68) ∨ (¬p 112)) ∧ (((¬p 67) ∨ (¬p 123)) ∧ ((¬p 67) ∨ (¬p 124))))))) ∧ ((((((¬p 68) ∨ (¬p 123)) ∧ ((¬p 68) ∨ (¬p 124))) ∧ (((¬p 69) ∨ (¬p 71)) ∧ (((¬p 69) ∨ (¬p 72)) ∧ ((¬p 70) ∨ (¬p 71))))) ∧ ((((¬p 70) ∨ (¬p 72)) ∧ ((¬p 69) ∨ (¬p 73))) ∧ (((¬p 69) ∨ (¬p 74)) ∧ (((¬p 70) ∨ (¬p 73)) ∧ ((¬p 70) ∨ (¬p 74)))))) ∧ (((((¬p 69) ∨ (¬p 75)) ∧ ((¬p 69) ∨ (¬p 76))) ∧ (((¬p 70) ∨ (¬p 75)) ∧ (((¬p 70) ∨ (¬p 76)) ∧ ((¬p 69) ∨ (¬p 81))))) ∧ ((((¬p 69) ∨ (¬p 82)) ∧ (((¬p 70) ∨ (¬p 81)) ∧ ((¬p 70) ∨ (¬p 82)))) ∧ (((¬p 69) ∨ (¬p 83)) ∧ (((¬p 69) ∨ (¬p 84)) ∧ ((¬p 70) ∨ (¬p 83))))))))

theorem eightCNFPart24_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart24 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 67) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 86) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject451 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 68) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 85) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject451 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 68) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 86) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject451 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 67) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 91) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject452 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 67) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 92) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject452 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 68) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 91) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject452 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 68) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 92) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject452 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 67) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 101) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject449 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 67) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 102) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject449 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 68) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 101) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject449 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 68) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 102) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject449 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 67) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 105) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject446 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 67) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 106) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject446 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 68) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 105) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject446 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 68) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 106) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject446 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 67) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 111) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject444 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 67) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 112) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject444 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 68) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 111) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject444 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 68) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 112) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject444 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 67) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 123) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject443 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 67) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 124) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject443 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 68) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 123) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject443 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 68) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 124) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject443 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 69) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 71) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject467 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 69) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 72) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject467 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 70) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 71) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject467 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 70) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 72) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject467 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 69) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 73) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject469 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 69) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 74) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject469 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 70) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 73) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject469 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 70) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 74) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject469 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 69) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 75) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject472 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 69) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 76) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject472 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 70) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 75) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject472 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 70) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 76) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject472 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 69) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 81) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject470 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 69) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 82) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject470 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 70) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 81) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject470 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 70) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 82) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject470 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 69) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 83) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject473 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 69) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 84) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject473 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 70) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 83) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject473 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart25 (p : Nat → Prop) : Prop :=
  (((((((¬p 70) ∨ (¬p 84)) ∧ ((¬p 69) ∨ (¬p 89))) ∧ (((¬p 69) ∨ (¬p 90)) ∧ (((¬p 70) ∨ (¬p 89)) ∧ ((¬p 70) ∨ (¬p 90))))) ∧ ((((¬p 69) ∨ (¬p 101)) ∧ ((¬p 69) ∨ (¬p 102))) ∧ (((¬p 70) ∨ (¬p 101)) ∧ (((¬p 70) ∨ (¬p 102)) ∧ ((¬p 69) ∨ (¬p 103)))))) ∧ (((((¬p 69) ∨ (¬p 104)) ∧ ((¬p 70) ∨ (¬p 103))) ∧ (((¬p 70) ∨ (¬p 104)) ∧ (((¬p 69) ∨ (¬p 109)) ∧ ((¬p 69) ∨ (¬p 110))))) ∧ ((((¬p 70) ∨ (¬p 109)) ∧ (((¬p 70) ∨ (¬p 110)) ∧ ((¬p 69) ∨ (¬p 121)))) ∧ (((¬p 69) ∨ (¬p 122)) ∧ (((¬p 70) ∨ (¬p 121)) ∧ ((¬p 70) ∨ (¬p 122))))))) ∧ ((((((¬p 71) ∨ (¬p 133)) ∧ ((¬p 71) ∨ (¬p 134))) ∧ (((¬p 72) ∨ (¬p 133)) ∧ (((¬p 72) ∨ (¬p 134)) ∧ ((¬p 71) ∨ (¬p 135))))) ∧ ((((¬p 71) ∨ (¬p 136)) ∧ (((¬p 72) ∨ (¬p 135)) ∧ ((¬p 72) ∨ (¬p 136)))) ∧ (((¬p 71) ∨ (¬p 137)) ∧ (((¬p 71) ∨ (¬p 138)) ∧ ((¬p 72) ∨ (¬p 137)))))) ∧ (((((¬p 72) ∨ (¬p 138)) ∧ ((¬p 71) ∨ (¬p 139))) ∧ (((¬p 71) ∨ (¬p 140)) ∧ (((¬p 72) ∨ (¬p 139)) ∧ ((¬p 72) ∨ (¬p 140))))) ∧ ((((¬p 73) ∨ (¬p 127)) ∧ (((¬p 73) ∨ (¬p 128)) ∧ ((¬p 74) ∨ (¬p 127)))) ∧ (((¬p 74) ∨ (¬p 128)) ∧ (((¬p 73) ∨ (¬p 129)) ∧ ((¬p 73) ∨ (¬p 130))))))))

theorem eightCNFPart25_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart25 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 70) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 84) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject473 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 69) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 89) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject474 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 69) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 90) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject474 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 70) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 89) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject474 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 70) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 90) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject474 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 69) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 101) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject471 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 69) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 102) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject471 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 70) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 101) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject471 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 70) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 102) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject471 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 69) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 103) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject468 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 69) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 104) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject468 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 70) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 103) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject468 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 70) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 104) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject468 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 69) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 109) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject466 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 69) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 110) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject466 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 70) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 109) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject466 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 70) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 110) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject466 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 69) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 121) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject465 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 69) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 122) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject465 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 70) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 121) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject465 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 70) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 122) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject465 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 71) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 133) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject362 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 71) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 134) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject362 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 72) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 133) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject362 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 72) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 134) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject362 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 71) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 135) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject257 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 71) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 136) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject257 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 72) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 135) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject257 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 72) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 136) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject257 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 71) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 137) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject174 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 71) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 138) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject174 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 72) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 137) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject174 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 72) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 138) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject174 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 71) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 139) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject110 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 71) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 140) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject110 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 72) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 139) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject110 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 72) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 140) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject110 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 73) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 127) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject364 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 73) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 128) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject364 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 74) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 127) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject364 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 74) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 128) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject364 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 73) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 129) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject259 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 73) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 130) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject259 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart26 (p : Nat → Prop) : Prop :=
  (((((((¬p 74) ∨ (¬p 129)) ∧ ((¬p 74) ∨ (¬p 130))) ∧ (((¬p 73) ∨ (¬p 131)) ∧ (((¬p 73) ∨ (¬p 132)) ∧ ((¬p 74) ∨ (¬p 131))))) ∧ ((((¬p 74) ∨ (¬p 132)) ∧ ((¬p 73) ∨ (¬p 139))) ∧ (((¬p 73) ∨ (¬p 140)) ∧ (((¬p 74) ∨ (¬p 139)) ∧ ((¬p 74) ∨ (¬p 140)))))) ∧ (((((¬p 75) ∨ (¬p 123)) ∧ ((¬p 75) ∨ (¬p 124))) ∧ (((¬p 76) ∨ (¬p 123)) ∧ (((¬p 76) ∨ (¬p 124)) ∧ ((¬p 75) ∨ (¬p 125))))) ∧ ((((¬p 75) ∨ (¬p 126)) ∧ (((¬p 76) ∨ (¬p 125)) ∧ ((¬p 76) ∨ (¬p 126)))) ∧ (((¬p 75) ∨ (¬p 131)) ∧ (((¬p 75) ∨ (¬p 132)) ∧ ((¬p 76) ∨ (¬p 131))))))) ∧ ((((((¬p 76) ∨ (¬p 132)) ∧ ((¬p 75) ∨ (¬p 137))) ∧ (((¬p 75) ∨ (¬p 138)) ∧ (((¬p 76) ∨ (¬p 137)) ∧ ((¬p 76) ∨ (¬p 138))))) ∧ ((((¬p 77) ∨ (¬p 121)) ∧ (((¬p 77) ∨ (¬p 122)) ∧ ((¬p 78) ∨ (¬p 121)))) ∧ (((¬p 78) ∨ (¬p 122)) ∧ (((¬p 77) ∨ (¬p 125)) ∧ ((¬p 77) ∨ (¬p 126)))))) ∧ (((((¬p 78) ∨ (¬p 125)) ∧ ((¬p 78) ∨ (¬p 126))) ∧ (((¬p 77) ∨ (¬p 129)) ∧ (((¬p 77) ∨ (¬p 130)) ∧ ((¬p 78) ∨ (¬p 129))))) ∧ ((((¬p 78) ∨ (¬p 130)) ∧ (((¬p 77) ∨ (¬p 135)) ∧ ((¬p 77) ∨ (¬p 136)))) ∧ (((¬p 78) ∨ (¬p 135)) ∧ (((¬p 78) ∨ (¬p 136)) ∧ ((¬p 79) ∨ (¬p 121))))))))

theorem eightCNFPart26_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart26 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 74) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 129) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject259 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 74) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 130) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject259 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 73) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 131) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject176 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 73) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 132) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject176 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 74) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 131) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject176 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 74) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 132) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject176 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 73) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 139) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject62 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 73) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 140) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject62 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 74) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 139) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject62 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 74) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 140) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject62 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 75) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 123) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject368 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 75) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 124) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject368 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 76) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 123) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject368 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 76) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 124) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject368 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 75) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 125) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject263 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 75) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 126) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject263 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 76) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 125) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject263 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 76) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 126) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject263 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 75) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 131) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject112 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 75) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 132) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject112 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 76) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 131) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject112 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 76) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 132) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject112 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 75) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 137) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject64 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 75) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 138) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject64 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 76) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 137) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject64 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 76) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 138) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject64 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 77) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 121) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject375 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 77) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 122) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject375 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 78) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 121) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject375 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 78) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 122) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject375 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 77) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 125) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject180 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 77) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 126) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject180 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 78) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 125) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject180 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 78) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 126) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject180 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 77) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 129) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject116 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 77) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 130) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject116 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 78) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 129) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject116 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 78) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 130) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject116 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 77) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 135) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject68 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 77) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 136) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject68 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 78) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 135) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject68 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 78) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 136) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject68 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 79) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 121) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject270 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart27 (p : Nat → Prop) : Prop :=
  (((((((¬p 79) ∨ (¬p 122)) ∧ ((¬p 80) ∨ (¬p 121))) ∧ (((¬p 80) ∨ (¬p 122)) ∧ (((¬p 79) ∨ (¬p 123)) ∧ ((¬p 79) ∨ (¬p 124))))) ∧ ((((¬p 80) ∨ (¬p 123)) ∧ ((¬p 80) ∨ (¬p 124))) ∧ (((¬p 79) ∨ (¬p 127)) ∧ (((¬p 79) ∨ (¬p 128)) ∧ ((¬p 80) ∨ (¬p 127)))))) ∧ (((((¬p 80) ∨ (¬p 128)) ∧ ((¬p 79) ∨ (¬p 133))) ∧ (((¬p 79) ∨ (¬p 134)) ∧ (((¬p 80) ∨ (¬p 133)) ∧ ((¬p 80) ∨ (¬p 134))))) ∧ ((((¬p 81) ∨ (¬p 115)) ∧ (((¬p 81) ∨ (¬p 116)) ∧ ((¬p 82) ∨ (¬p 115)))) ∧ (((¬p 82) ∨ (¬p 116)) ∧ (((¬p 81) ∨ (¬p 117)) ∧ ((¬p 81) ∨ (¬p 118))))))) ∧ ((((((¬p 82) ∨ (¬p 117)) ∧ ((¬p 82) ∨ (¬p 118))) ∧ (((¬p 81) ∨ (¬p 119)) ∧ (((¬p 81) ∨ (¬p 120)) ∧ ((¬p 82) ∨ (¬p 119))))) ∧ ((((¬p 82) ∨ (¬p 120)) ∧ (((¬p 81) ∨ (¬p 139)) ∧ ((¬p 81) ∨ (¬p 140)))) ∧ (((¬p 82) ∨ (¬p 139)) ∧ (((¬p 82) ∨ (¬p 140)) ∧ ((¬p 83) ∨ (¬p 111)))))) ∧ (((((¬p 83) ∨ (¬p 112)) ∧ ((¬p 84) ∨ (¬p 111))) ∧ (((¬p 84) ∨ (¬p 112)) ∧ (((¬p 83) ∨ (¬p 113)) ∧ ((¬p 83) ∨ (¬p 114))))) ∧ ((((¬p 84) ∨ (¬p 113)) ∧ (((¬p 84) ∨ (¬p 114)) ∧ ((¬p 83) ∨ (¬p 119)))) ∧ (((¬p 83) ∨ (¬p 120)) ∧ (((¬p 84) ∨ (¬p 119)) ∧ ((¬p 84) ∨ (¬p 120))))))))

theorem eightCNFPart27_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart27 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 79) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 122) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject270 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 80) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 121) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject270 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 80) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 122) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject270 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 79) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 123) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject187 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 79) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 124) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject187 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 80) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 123) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject187 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 80) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 124) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject187 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 79) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 127) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject123 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 79) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 128) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject123 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 80) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 127) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject123 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 80) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 128) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject123 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 79) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 133) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject75 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 79) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 134) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject75 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 80) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 133) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject75 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 80) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 134) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject75 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 81) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 115) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject365 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 81) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 116) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject365 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 82) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 115) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject365 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 82) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 116) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject365 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 81) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 117) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject260 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 81) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 118) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject260 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 82) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 117) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject260 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 82) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 118) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject260 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 81) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 119) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject177 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 81) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 120) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject177 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 82) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 119) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject177 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 82) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 120) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject177 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 81) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 139) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject27 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 81) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 140) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject27 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 82) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 139) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject27 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 82) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 140) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject27 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 83) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 111) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject369 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 83) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 112) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject369 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 84) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 111) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject369 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 84) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 112) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject369 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 83) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 113) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject264 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 83) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 114) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject264 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 84) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 113) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject264 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 84) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 114) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject264 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 83) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 119) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject113 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 83) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 120) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject113 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 84) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 119) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject113 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 84) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 120) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject113 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart28 (p : Nat → Prop) : Prop :=
  (((((((¬p 83) ∨ (¬p 137)) ∧ ((¬p 83) ∨ (¬p 138))) ∧ (((¬p 84) ∨ (¬p 137)) ∧ (((¬p 84) ∨ (¬p 138)) ∧ ((¬p 85) ∨ (¬p 109))))) ∧ ((((¬p 85) ∨ (¬p 110)) ∧ ((¬p 86) ∨ (¬p 109))) ∧ (((¬p 86) ∨ (¬p 110)) ∧ (((¬p 85) ∨ (¬p 113)) ∧ ((¬p 85) ∨ (¬p 114)))))) ∧ (((((¬p 86) ∨ (¬p 113)) ∧ ((¬p 86) ∨ (¬p 114))) ∧ (((¬p 85) ∨ (¬p 117)) ∧ (((¬p 85) ∨ (¬p 118)) ∧ ((¬p 86) ∨ (¬p 117))))) ∧ ((((¬p 86) ∨ (¬p 118)) ∧ (((¬p 85) ∨ (¬p 135)) ∧ ((¬p 85) ∨ (¬p 136)))) ∧ (((¬p 86) ∨ (¬p 135)) ∧ (((¬p 86) ∨ (¬p 136)) ∧ ((¬p 87) ∨ (¬p 109))))))) ∧ ((((((¬p 87) ∨ (¬p 110)) ∧ ((¬p 88) ∨ (¬p 109))) ∧ (((¬p 88) ∨ (¬p 110)) ∧ (((¬p 87) ∨ (¬p 111)) ∧ ((¬p 87) ∨ (¬p 112))))) ∧ ((((¬p 88) ∨ (¬p 111)) ∧ (((¬p 88) ∨ (¬p 112)) ∧ ((¬p 87) ∨ (¬p 115)))) ∧ (((¬p 87) ∨ (¬p 116)) ∧ (((¬p 88) ∨ (¬p 115)) ∧ ((¬p 88) ∨ (¬p 116)))))) ∧ (((((¬p 87) ∨ (¬p 133)) ∧ ((¬p 87) ∨ (¬p 134))) ∧ (((¬p 88) ∨ (¬p 133)) ∧ (((¬p 88) ∨ (¬p 134)) ∧ ((¬p 89) ∨ (¬p 105))))) ∧ ((((¬p 89) ∨ (¬p 106)) ∧ (((¬p 90) ∨ (¬p 105)) ∧ ((¬p 90) ∨ (¬p 106)))) ∧ (((¬p 89) ∨ (¬p 107)) ∧ (((¬p 89) ∨ (¬p 108)) ∧ ((¬p 90) ∨ (¬p 107))))))))

theorem eightCNFPart28_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart28 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 83) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 137) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject29 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 83) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 138) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject29 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 84) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 137) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject29 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 84) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 138) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject29 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 85) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 109) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject376 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 85) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 110) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject376 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 86) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 109) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject376 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 86) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 110) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject376 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 85) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 113) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject181 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 85) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 114) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject181 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 86) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 113) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject181 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 86) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 114) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject181 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 85) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 117) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject117 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 85) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 118) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject117 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 86) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 117) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject117 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 86) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 118) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject117 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 85) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 135) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject33 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 85) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 136) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject33 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 86) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 135) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject33 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 86) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 136) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject33 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 87) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 109) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject271 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 87) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 110) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject271 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 88) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 109) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject271 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 88) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 110) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject271 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 87) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 111) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject188 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 87) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 112) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject188 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 88) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 111) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject188 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 88) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 112) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject188 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 87) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 115) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject124 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 87) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 116) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject124 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 88) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 115) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject124 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 88) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 116) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject124 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 87) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 133) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject40 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 87) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 134) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject40 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 88) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 133) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject40 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 88) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 134) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject40 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 89) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 105) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject371 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 89) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 106) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject371 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 90) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 105) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject371 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 90) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 106) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject371 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 89) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 107) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject266 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 89) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 108) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject266 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 90) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 107) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject266 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart29 (p : Nat → Prop) : Prop :=
  (((((((¬p 90) ∨ (¬p 108)) ∧ ((¬p 89) ∨ (¬p 119))) ∧ (((¬p 89) ∨ (¬p 120)) ∧ (((¬p 90) ∨ (¬p 119)) ∧ ((¬p 90) ∨ (¬p 120))))) ∧ ((((¬p 89) ∨ (¬p 131)) ∧ ((¬p 89) ∨ (¬p 132))) ∧ (((¬p 90) ∨ (¬p 131)) ∧ (((¬p 90) ∨ (¬p 132)) ∧ ((¬p 91) ∨ (¬p 103)))))) ∧ (((((¬p 91) ∨ (¬p 104)) ∧ ((¬p 92) ∨ (¬p 103))) ∧ (((¬p 92) ∨ (¬p 104)) ∧ (((¬p 91) ∨ (¬p 107)) ∧ ((¬p 91) ∨ (¬p 108))))) ∧ ((((¬p 92) ∨ (¬p 107)) ∧ (((¬p 92) ∨ (¬p 108)) ∧ ((¬p 91) ∨ (¬p 117)))) ∧ (((¬p 91) ∨ (¬p 118)) ∧ (((¬p 92) ∨ (¬p 117)) ∧ ((¬p 92) ∨ (¬p 118))))))) ∧ ((((((¬p 91) ∨ (¬p 129)) ∧ ((¬p 91) ∨ (¬p 130))) ∧ (((¬p 92) ∨ (¬p 129)) ∧ (((¬p 92) ∨ (¬p 130)) ∧ ((¬p 93) ∨ (¬p 103))))) ∧ ((((¬p 93) ∨ (¬p 104)) ∧ (((¬p 94) ∨ (¬p 103)) ∧ ((¬p 94) ∨ (¬p 104)))) ∧ (((¬p 93) ∨ (¬p 105)) ∧ (((¬p 93) ∨ (¬p 106)) ∧ ((¬p 94) ∨ (¬p 105)))))) ∧ (((((¬p 94) ∨ (¬p 106)) ∧ ((¬p 93) ∨ (¬p 115))) ∧ (((¬p 93) ∨ (¬p 116)) ∧ (((¬p 94) ∨ (¬p 115)) ∧ ((¬p 94) ∨ (¬p 116))))) ∧ ((((¬p 93) ∨ (¬p 127)) ∧ (((¬p 93) ∨ (¬p 128)) ∧ ((¬p 94) ∨ (¬p 127)))) ∧ (((¬p 94) ∨ (¬p 128)) ∧ (((¬p 95) ∨ (¬p 101)) ∧ ((¬p 95) ∨ (¬p 102))))))))

theorem eightCNFPart29_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart29 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 90) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 108) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject266 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 89) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 119) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject65 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 89) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 120) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject65 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 90) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 119) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject65 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 90) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 120) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject65 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 89) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 131) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject30 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 89) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 132) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject30 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 90) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 131) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject30 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 90) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 132) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject30 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 91) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 103) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject378 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 91) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 104) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject378 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 92) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 103) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject378 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 92) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 104) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject378 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 91) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 107) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject183 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 91) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 108) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject183 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 92) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 107) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject183 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 92) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 108) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject183 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 91) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 117) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject69 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 91) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 118) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject69 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 92) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 117) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject69 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 92) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 118) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject69 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 91) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 129) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject34 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 91) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 130) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject34 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 92) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 129) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject34 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 92) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 130) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject34 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 93) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 103) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject273 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 93) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 104) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject273 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 94) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 103) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject273 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 94) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 104) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject273 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 93) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 105) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject190 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 93) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 106) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject190 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 94) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 105) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject190 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 94) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 106) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject190 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 93) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 115) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject76 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 93) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 116) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject76 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 94) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 115) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject76 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 94) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 116) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject76 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 93) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 127) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject41 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 93) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 128) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject41 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 94) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 127) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject41 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 94) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 128) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject41 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 95) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 101) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject381 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 95) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 102) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject381 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart30 (p : Nat → Prop) : Prop :=
  (((((((¬p 96) ∨ (¬p 101)) ∧ ((¬p 96) ∨ (¬p 102))) ∧ (((¬p 95) ∨ (¬p 107)) ∧ (((¬p 95) ∨ (¬p 108)) ∧ ((¬p 96) ∨ (¬p 107))))) ∧ ((((¬p 96) ∨ (¬p 108)) ∧ ((¬p 95) ∨ (¬p 113))) ∧ (((¬p 95) ∨ (¬p 114)) ∧ (((¬p 96) ∨ (¬p 113)) ∧ ((¬p 96) ∨ (¬p 114)))))) ∧ (((((¬p 95) ∨ (¬p 125)) ∧ ((¬p 95) ∨ (¬p 126))) ∧ (((¬p 96) ∨ (¬p 125)) ∧ (((¬p 96) ∨ (¬p 126)) ∧ ((¬p 97) ∨ (¬p 101))))) ∧ ((((¬p 97) ∨ (¬p 102)) ∧ (((¬p 98) ∨ (¬p 101)) ∧ ((¬p 98) ∨ (¬p 102)))) ∧ (((¬p 97) ∨ (¬p 105)) ∧ (((¬p 97) ∨ (¬p 106)) ∧ ((¬p 98) ∨ (¬p 105))))))) ∧ ((((((¬p 98) ∨ (¬p 106)) ∧ ((¬p 97) ∨ (¬p 111))) ∧ (((¬p 97) ∨ (¬p 112)) ∧ (((¬p 98) ∨ (¬p 111)) ∧ ((¬p 98) ∨ (¬p 112))))) ∧ ((((¬p 97) ∨ (¬p 123)) ∧ (((¬p 97) ∨ (¬p 124)) ∧ ((¬p 98) ∨ (¬p 123)))) ∧ (((¬p 98) ∨ (¬p 124)) ∧ (((¬p 99) ∨ (¬p 101)) ∧ ((¬p 99) ∨ (¬p 102)))))) ∧ (((((¬p 100) ∨ (¬p 101)) ∧ ((¬p 100) ∨ (¬p 102))) ∧ (((¬p 99) ∨ (¬p 103)) ∧ (((¬p 99) ∨ (¬p 104)) ∧ ((¬p 100) ∨ (¬p 103))))) ∧ ((((¬p 100) ∨ (¬p 104)) ∧ (((¬p 99) ∨ (¬p 109)) ∧ ((¬p 99) ∨ (¬p 110)))) ∧ (((¬p 100) ∨ (¬p 109)) ∧ (((¬p 100) ∨ (¬p 110)) ∧ ((¬p 99) ∨ (¬p 121))))))))

theorem eightCNFPart30_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart30 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 96) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 101) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject381 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 96) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 102) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject381 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 95) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 107) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject119 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 95) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 108) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject119 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 96) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 107) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject119 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 96) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 108) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject119 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 95) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 113) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject71 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 95) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 114) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject71 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 96) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 113) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject71 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 96) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 114) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject71 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 95) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 125) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject36 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 95) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 126) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject36 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 96) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 125) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject36 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 96) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 126) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject36 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 97) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 101) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject276 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 97) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 102) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject276 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 98) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 101) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject276 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 98) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 102) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject276 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 97) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 105) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject126 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 97) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 106) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject126 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 98) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 105) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject126 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 98) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 106) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject126 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 97) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 111) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject78 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 97) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 112) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject78 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 98) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 111) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject78 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 98) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 112) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject78 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 97) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 123) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject43 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 97) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 124) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject43 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 98) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 123) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject43 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 98) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 124) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject43 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 99) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 101) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject193 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 99) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 102) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject193 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 100) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 101) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject193 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 100) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 102) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject193 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 99) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 103) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject129 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 99) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 104) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject129 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 100) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 103) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject129 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 100) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 104) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject129 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 99) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 109) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject81 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 99) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 110) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject81 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 100) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 109) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject81 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 100) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 110) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject81 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 99) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 121) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject46 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩⟩⟩

def eightCNFPart31 (p : Nat → Prop) : Prop :=
  (((((((¬p 99) ∨ (¬p 122)) ∧ ((¬p 100) ∨ (¬p 121))) ∧ (((¬p 100) ∨ (¬p 122)) ∧ (((¬p 101) ∨ (¬p 139)) ∧ ((¬p 101) ∨ (¬p 140))))) ∧ ((((¬p 102) ∨ (¬p 139)) ∧ ((¬p 102) ∨ (¬p 140))) ∧ (((¬p 103) ∨ (¬p 137)) ∧ (((¬p 103) ∨ (¬p 138)) ∧ ((¬p 104) ∨ (¬p 137)))))) ∧ (((((¬p 104) ∨ (¬p 138)) ∧ ((¬p 105) ∨ (¬p 135))) ∧ (((¬p 105) ∨ (¬p 136)) ∧ (((¬p 106) ∨ (¬p 135)) ∧ ((¬p 106) ∨ (¬p 136))))) ∧ ((((¬p 107) ∨ (¬p 133)) ∧ (((¬p 107) ∨ (¬p 134)) ∧ ((¬p 108) ∨ (¬p 133)))) ∧ (((¬p 108) ∨ (¬p 134)) ∧ (((¬p 109) ∨ (¬p 131)) ∧ ((¬p 109) ∨ (¬p 132))))))) ∧ ((((((¬p 110) ∨ (¬p 131)) ∧ ((¬p 110) ∨ (¬p 132))) ∧ (((¬p 111) ∨ (¬p 129)) ∧ (((¬p 111) ∨ (¬p 130)) ∧ ((¬p 112) ∨ (¬p 129))))) ∧ ((((¬p 112) ∨ (¬p 130)) ∧ (((¬p 113) ∨ (¬p 127)) ∧ ((¬p 113) ∨ (¬p 128)))) ∧ (((¬p 114) ∨ (¬p 127)) ∧ (((¬p 114) ∨ (¬p 128)) ∧ ((¬p 115) ∨ (¬p 125)))))) ∧ (((((¬p 115) ∨ (¬p 126)) ∧ ((¬p 116) ∨ (¬p 125))) ∧ (((¬p 116) ∨ (¬p 126)) ∧ (((¬p 117) ∨ (¬p 123)) ∧ ((¬p 117) ∨ (¬p 124))))) ∧ ((((¬p 118) ∨ (¬p 123)) ∧ (((¬p 118) ∨ (¬p 124)) ∧ ((¬p 119) ∨ (¬p 121)))) ∧ (((¬p 119) ∨ (¬p 122)) ∧ (((¬p 120) ∨ (¬p 121)) ∧ ((¬p 120) ∨ (¬p 122))))))))

theorem eightCNFPart31_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    eightCNFPart31 (eightCNFProps e) := by
  let p := eightCNFProps e
  exact ⟨⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 99) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 122) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject46 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 100) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 121) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject46 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 100) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 122) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject46 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 101) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 139) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject2 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 101) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 140) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject2 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 102) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 139) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject2 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 102) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 140) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject2 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 103) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 137) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject4 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 103) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 138) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject4 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 104) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 137) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject4 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 104) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 138) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject4 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 105) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 135) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject8 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 105) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 136) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject8 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 106) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 135) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject8 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 106) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 136) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject8 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 107) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 133) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject15 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 107) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 134) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject15 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 108) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 133) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject15 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 108) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 134) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject15 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 109) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 131) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject5 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 109) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 132) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject5 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 110) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 131) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject5 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 110) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 132) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject5 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 111) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 129) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject9 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 111) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 130) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject9 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 112) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 129) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject9 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 112) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 130) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject9 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 113) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 127) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject16 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 113) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 128) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject16 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 114) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 127) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject16 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 114) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 128) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject16 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 115) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 125) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject11 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩⟩⟩, ⟨⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 115) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 126) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject11 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 116) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 125) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject11 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩)⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 116) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 126) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject11 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 117) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 123) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject18 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 117) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 124) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject18 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩)⟩⟩⟩, ⟨⟨(Classical.byContradiction fun hn =>
    let a0 : (p 118) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 123) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject18 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 118) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 124) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject18 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 119) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 121) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject21 e hnot) ⟨(Or.inl a0), (Or.inl a1)⟩)⟩⟩, ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 119) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 122) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject21 e hnot) ⟨(Or.inl a0), (Or.inr a1)⟩), ⟨(Classical.byContradiction fun hn =>
    let a0 : (p 120) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 121) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject21 e hnot) ⟨(Or.inr a0), (Or.inl a1)⟩), (Classical.byContradiction fun hn =>
    let a0 : (p 120) := (Classical.byContradiction (fun z => hn (Or.inl z)))
    let a1 : (p 122) := (Classical.byContradiction (fun z => hn (Or.inr z)))
    (eightReject21 e hnot) ⟨(Or.inr a0), (Or.inr a1)⟩)⟩⟩⟩⟩⟩⟩

theorem eightCNF_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    EightRup.EightCNF (eightCNFProps e) :=
  ⟨⟨⟨⟨⟨(eightCNFPart0_of_no_cover e hnot), (eightCNFPart1_of_no_cover e hnot)⟩, ⟨(eightCNFPart2_of_no_cover e hnot), (eightCNFPart3_of_no_cover e hnot)⟩⟩, ⟨⟨(eightCNFPart4_of_no_cover e hnot), (eightCNFPart5_of_no_cover e hnot)⟩, ⟨(eightCNFPart6_of_no_cover e hnot), (eightCNFPart7_of_no_cover e hnot)⟩⟩⟩, ⟨⟨⟨(eightCNFPart8_of_no_cover e hnot), (eightCNFPart9_of_no_cover e hnot)⟩, ⟨(eightCNFPart10_of_no_cover e hnot), (eightCNFPart11_of_no_cover e hnot)⟩⟩, ⟨⟨(eightCNFPart12_of_no_cover e hnot), (eightCNFPart13_of_no_cover e hnot)⟩, ⟨(eightCNFPart14_of_no_cover e hnot), (eightCNFPart15_of_no_cover e hnot)⟩⟩⟩⟩, ⟨⟨⟨⟨(eightCNFPart16_of_no_cover e hnot), (eightCNFPart17_of_no_cover e hnot)⟩, ⟨(eightCNFPart18_of_no_cover e hnot), (eightCNFPart19_of_no_cover e hnot)⟩⟩, ⟨⟨(eightCNFPart20_of_no_cover e hnot), (eightCNFPart21_of_no_cover e hnot)⟩, ⟨(eightCNFPart22_of_no_cover e hnot), (eightCNFPart23_of_no_cover e hnot)⟩⟩⟩, ⟨⟨⟨(eightCNFPart24_of_no_cover e hnot), (eightCNFPart25_of_no_cover e hnot)⟩, ⟨(eightCNFPart26_of_no_cover e hnot), (eightCNFPart27_of_no_cover e hnot)⟩⟩, ⟨⟨(eightCNFPart28_of_no_cover e hnot), (eightCNFPart29_of_no_cover e hnot)⟩, ⟨(eightCNFPart30_of_no_cover e hnot), (eightCNFPart31_of_no_cover e hnot)⟩⟩⟩⟩⟩

theorem eightProp_true_of_cnf_unsat
    (hunsat : ∀ p : Nat → Prop, EightRup.EightCNF p → False)
    (e : Nat → Prop) : eightPropSearch e :=
  Classical.byContradiction fun hnot =>
    hunsat (eightCNFProps e) (eightCNF_of_no_cover e hnot)

end A403114
