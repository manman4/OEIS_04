import A403114Lean.EightProps
namespace A403114
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem eightReject0 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 23) ∧ (e 24) ∧ (e 25) ∧ (e 26) ∧ (e 27) ∧ (e 28)) ∨ ((¬e 23) ∧ (¬e 24) ∧ (¬e 25) ∧ (¬e 26) ∧ (¬e 27) ∧ (¬e 28))) :=
  fun hp => hnot (Or.inl (Or.inl hp))

theorem eightReject1 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 20) ∧ (e 21) ∧ (e 22) ∧ (e 26) ∧ (e 27) ∧ (e 28)) ∨ ((¬e 20) ∧ (¬e 21) ∧ (¬e 22) ∧ (¬e 26) ∧ (¬e 27) ∧ (¬e 28))) :=
  fun hp => hnot (Or.inl (Or.inr (Or.inl hp)))

theorem eightReject2 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 14) ∧ (e 15) ∧ (e 19)) ∨ ((¬e 14) ∧ (¬e 15) ∧ (¬e 19))) ∧ (((e 26) ∧ (e 27) ∧ (e 28)) ∨ ((¬e 26) ∧ (¬e 27) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inl (Or.inr (Or.inr (Or.inl hp))))

theorem eightReject3 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 19) ∧ (e 21) ∧ (e 22) ∧ (e 24) ∧ (e 25) ∧ (e 28)) ∨ ((¬e 19) ∧ (¬e 21) ∧ (¬e 22) ∧ (¬e 24) ∧ (¬e 25) ∧ (¬e 28))) :=
  fun hp => hnot (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp)))))

theorem eightReject4 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 14) ∧ (e 16) ∧ (e 20)) ∨ ((¬e 14) ∧ (¬e 16) ∧ (¬e 20))) ∧ (((e 24) ∧ (e 25) ∧ (e 28)) ∨ ((¬e 24) ∧ (¬e 25) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))

theorem eightReject5 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 15) ∧ (e 16) ∧ (e 23)) ∨ ((¬e 15) ∧ (¬e 16) ∧ (¬e 23))) ∧ (((e 21) ∧ (e 22) ∧ (e 28)) ∨ ((¬e 21) ∧ (¬e 22) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))

theorem eightReject6 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 14) ∧ (e 15) ∧ (e 16) ∧ (e 19) ∧ (e 20) ∧ (e 23)) ∨ ((¬e 14) ∧ (¬e 15) ∧ (¬e 16) ∧ (¬e 19) ∧ (¬e 20) ∧ (¬e 23))) :=
  fun hp => hnot (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))

theorem eightReject7 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 19) ∧ (e 20) ∧ (e 22) ∧ (e 23) ∧ (e 25) ∧ (e 27)) ∨ ((¬e 19) ∧ (¬e 20) ∧ (¬e 22) ∧ (¬e 23) ∧ (¬e 25) ∧ (¬e 27))) :=
  fun hp => hnot (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))

theorem eightReject8 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 14) ∧ (e 17) ∧ (e 21)) ∨ ((¬e 14) ∧ (¬e 17) ∧ (¬e 21))) ∧ (((e 23) ∧ (e 25) ∧ (e 27)) ∨ ((¬e 23) ∧ (¬e 25) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))

theorem eightReject9 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 15) ∧ (e 17) ∧ (e 24)) ∨ ((¬e 15) ∧ (¬e 17) ∧ (¬e 24))) ∧ (((e 20) ∧ (e 22) ∧ (e 27)) ∨ ((¬e 20) ∧ (¬e 22) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))

theorem eightReject10 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 14) ∧ (e 15) ∧ (e 17) ∧ (e 19) ∧ (e 21) ∧ (e 24)) ∨ ((¬e 14) ∧ (¬e 15) ∧ (¬e 17) ∧ (¬e 19) ∧ (¬e 21) ∧ (¬e 24))) :=
  fun hp => hnot (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))

theorem eightReject11 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 16) ∧ (e 17) ∧ (e 26)) ∨ ((¬e 16) ∧ (¬e 17) ∧ (¬e 26))) ∧ (((e 19) ∧ (e 22) ∧ (e 25)) ∨ ((¬e 19) ∧ (¬e 22) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))

theorem eightReject12 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 14) ∧ (e 16) ∧ (e 17) ∧ (e 20) ∧ (e 21) ∧ (e 26)) ∨ ((¬e 14) ∧ (¬e 16) ∧ (¬e 17) ∧ (¬e 20) ∧ (¬e 21) ∧ (¬e 26))) :=
  fun hp => hnot (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))

theorem eightReject13 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 15) ∧ (e 16) ∧ (e 17) ∧ (e 23) ∧ (e 24) ∧ (e 26)) ∨ ((¬e 15) ∧ (¬e 16) ∧ (¬e 17) ∧ (¬e 23) ∧ (¬e 24) ∧ (¬e 26))) :=
  fun hp => hnot (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))

theorem eightReject14 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 19) ∧ (e 20) ∧ (e 21) ∧ (e 23) ∧ (e 24) ∧ (e 26)) ∨ ((¬e 19) ∧ (¬e 20) ∧ (¬e 21) ∧ (¬e 23) ∧ (¬e 24) ∧ (¬e 26))) :=
  fun hp => hnot (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))

theorem eightReject15 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 14) ∧ (e 18) ∧ (e 22)) ∨ ((¬e 14) ∧ (¬e 18) ∧ (¬e 22))) ∧ (((e 23) ∧ (e 24) ∧ (e 26)) ∨ ((¬e 23) ∧ (¬e 24) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))))))))))))

theorem eightReject16 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 15) ∧ (e 18) ∧ (e 25)) ∨ ((¬e 15) ∧ (¬e 18) ∧ (¬e 25))) ∧ (((e 20) ∧ (e 21) ∧ (e 26)) ∨ ((¬e 20) ∧ (¬e 21) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inl (Or.inl hp)))

theorem eightReject17 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 14) ∧ (e 15) ∧ (e 18) ∧ (e 19) ∧ (e 22) ∧ (e 25)) ∨ ((¬e 14) ∧ (¬e 15) ∧ (¬e 18) ∧ (¬e 19) ∧ (¬e 22) ∧ (¬e 25))) :=
  fun hp => hnot (Or.inr (Or.inl (Or.inr (Or.inl hp))))

theorem eightReject18 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 16) ∧ (e 18) ∧ (e 27)) ∨ ((¬e 16) ∧ (¬e 18) ∧ (¬e 27))) ∧ (((e 19) ∧ (e 21) ∧ (e 24)) ∨ ((¬e 19) ∧ (¬e 21) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp)))))

theorem eightReject19 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 14) ∧ (e 16) ∧ (e 18) ∧ (e 20) ∧ (e 22) ∧ (e 27)) ∨ ((¬e 14) ∧ (¬e 16) ∧ (¬e 18) ∧ (¬e 20) ∧ (¬e 22) ∧ (¬e 27))) :=
  fun hp => hnot (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp))))))

theorem eightReject20 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 15) ∧ (e 16) ∧ (e 18) ∧ (e 23) ∧ (e 25) ∧ (e 27)) ∨ ((¬e 15) ∧ (¬e 16) ∧ (¬e 18) ∧ (¬e 23) ∧ (¬e 25) ∧ (¬e 27))) :=
  fun hp => hnot (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))

theorem eightReject21 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 17) ∧ (e 18) ∧ (e 28)) ∨ ((¬e 17) ∧ (¬e 18) ∧ (¬e 28))) ∧ (((e 19) ∧ (e 20) ∧ (e 23)) ∨ ((¬e 19) ∧ (¬e 20) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))

theorem eightReject22 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 14) ∧ (e 17) ∧ (e 18) ∧ (e 21) ∧ (e 22) ∧ (e 28)) ∨ ((¬e 14) ∧ (¬e 17) ∧ (¬e 18) ∧ (¬e 21) ∧ (¬e 22) ∧ (¬e 28))) :=
  fun hp => hnot (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))

theorem eightReject23 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 15) ∧ (e 17) ∧ (e 18) ∧ (e 24) ∧ (e 25) ∧ (e 28)) ∨ ((¬e 15) ∧ (¬e 17) ∧ (¬e 18) ∧ (¬e 24) ∧ (¬e 25) ∧ (¬e 28))) :=
  fun hp => hnot (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))

theorem eightReject24 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 16) ∧ (e 17) ∧ (e 18) ∧ (e 26) ∧ (e 27) ∧ (e 28)) ∨ ((¬e 16) ∧ (¬e 17) ∧ (¬e 18) ∧ (¬e 26) ∧ (¬e 27) ∧ (¬e 28))) :=
  fun hp => hnot (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))

theorem eightReject27 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 9) ∧ (e 10) ∧ (e 19)) ∨ ((¬e 9) ∧ (¬e 10) ∧ (¬e 19))) ∧ (((e 26) ∧ (e 27) ∧ (e 28)) ∨ ((¬e 26) ∧ (¬e 27) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))

theorem eightReject29 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 9) ∧ (e 11) ∧ (e 20)) ∨ ((¬e 9) ∧ (¬e 11) ∧ (¬e 20))) ∧ (((e 24) ∧ (e 25) ∧ (e 28)) ∨ ((¬e 24) ∧ (¬e 25) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))

theorem eightReject30 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 10) ∧ (e 11) ∧ (e 23)) ∨ ((¬e 10) ∧ (¬e 11) ∧ (¬e 23))) ∧ (((e 21) ∧ (e 22) ∧ (e 28)) ∨ ((¬e 21) ∧ (¬e 22) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))

theorem eightReject31 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 9) ∧ (e 10) ∧ (e 11) ∧ (e 19) ∧ (e 20) ∧ (e 23)) ∨ ((¬e 9) ∧ (¬e 10) ∧ (¬e 11) ∧ (¬e 19) ∧ (¬e 20) ∧ (¬e 23))) :=
  fun hp => hnot (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))))))))))))))

theorem eightReject33 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 9) ∧ (e 12) ∧ (e 21)) ∨ ((¬e 9) ∧ (¬e 12) ∧ (¬e 21))) ∧ (((e 23) ∧ (e 25) ∧ (e 27)) ∨ ((¬e 23) ∧ (¬e 25) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp)))))

theorem eightReject34 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 10) ∧ (e 12) ∧ (e 24)) ∨ ((¬e 10) ∧ (¬e 12) ∧ (¬e 24))) ∧ (((e 20) ∧ (e 22) ∧ (e 27)) ∨ ((¬e 20) ∧ (¬e 22) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp))))))

theorem eightReject35 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 9) ∧ (e 10) ∧ (e 12) ∧ (e 19) ∧ (e 21) ∧ (e 24)) ∨ ((¬e 9) ∧ (¬e 10) ∧ (¬e 12) ∧ (¬e 19) ∧ (¬e 21) ∧ (¬e 24))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))

theorem eightReject36 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 11) ∧ (e 12) ∧ (e 26)) ∨ ((¬e 11) ∧ (¬e 12) ∧ (¬e 26))) ∧ (((e 19) ∧ (e 22) ∧ (e 25)) ∨ ((¬e 19) ∧ (¬e 22) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))

theorem eightReject37 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 9) ∧ (e 11) ∧ (e 12) ∧ (e 20) ∧ (e 21) ∧ (e 26)) ∨ ((¬e 9) ∧ (¬e 11) ∧ (¬e 12) ∧ (¬e 20) ∧ (¬e 21) ∧ (¬e 26))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))

theorem eightReject38 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 10) ∧ (e 11) ∧ (e 12) ∧ (e 23) ∧ (e 24) ∧ (e 26)) ∨ ((¬e 10) ∧ (¬e 11) ∧ (¬e 12) ∧ (¬e 23) ∧ (¬e 24) ∧ (¬e 26))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))

theorem eightReject40 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 9) ∧ (e 13) ∧ (e 22)) ∨ ((¬e 9) ∧ (¬e 13) ∧ (¬e 22))) ∧ (((e 23) ∧ (e 24) ∧ (e 26)) ∨ ((¬e 23) ∧ (¬e 24) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))

theorem eightReject41 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 10) ∧ (e 13) ∧ (e 25)) ∨ ((¬e 10) ∧ (¬e 13) ∧ (¬e 25))) ∧ (((e 20) ∧ (e 21) ∧ (e 26)) ∨ ((¬e 20) ∧ (¬e 21) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))

theorem eightReject42 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 9) ∧ (e 10) ∧ (e 13) ∧ (e 19) ∧ (e 22) ∧ (e 25)) ∨ ((¬e 9) ∧ (¬e 10) ∧ (¬e 13) ∧ (¬e 19) ∧ (¬e 22) ∧ (¬e 25))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))

theorem eightReject43 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 11) ∧ (e 13) ∧ (e 27)) ∨ ((¬e 11) ∧ (¬e 13) ∧ (¬e 27))) ∧ (((e 19) ∧ (e 21) ∧ (e 24)) ∨ ((¬e 19) ∧ (¬e 21) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))

theorem eightReject44 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 9) ∧ (e 11) ∧ (e 13) ∧ (e 20) ∧ (e 22) ∧ (e 27)) ∨ ((¬e 9) ∧ (¬e 11) ∧ (¬e 13) ∧ (¬e 20) ∧ (¬e 22) ∧ (¬e 27))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))

theorem eightReject45 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 10) ∧ (e 11) ∧ (e 13) ∧ (e 23) ∧ (e 25) ∧ (e 27)) ∨ ((¬e 10) ∧ (¬e 11) ∧ (¬e 13) ∧ (¬e 23) ∧ (¬e 25) ∧ (¬e 27))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))

theorem eightReject46 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 12) ∧ (e 13) ∧ (e 28)) ∨ ((¬e 12) ∧ (¬e 13) ∧ (¬e 28))) ∧ (((e 19) ∧ (e 20) ∧ (e 23)) ∨ ((¬e 19) ∧ (¬e 20) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))

theorem eightReject47 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 9) ∧ (e 12) ∧ (e 13) ∧ (e 21) ∧ (e 22) ∧ (e 28)) ∨ ((¬e 9) ∧ (¬e 12) ∧ (¬e 13) ∧ (¬e 21) ∧ (¬e 22) ∧ (¬e 28))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))))))))))))))

theorem eightReject48 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 10) ∧ (e 12) ∧ (e 13) ∧ (e 24) ∧ (e 25) ∧ (e 28)) ∨ ((¬e 10) ∧ (¬e 12) ∧ (¬e 13) ∧ (¬e 24) ∧ (¬e 25) ∧ (¬e 28))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hp)))))

theorem eightReject49 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 11) ∧ (e 12) ∧ (e 13) ∧ (e 26) ∧ (e 27) ∧ (e 28)) ∨ ((¬e 11) ∧ (¬e 12) ∧ (¬e 13) ∧ (¬e 26) ∧ (¬e 27) ∧ (¬e 28))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp))))))

theorem eightReject50 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 2) ∧ (e 8)) ∨ ((¬e 1) ∧ (¬e 2) ∧ (¬e 8))) ∧ (((e 26) ∧ (e 27) ∧ (e 28)) ∨ ((¬e 26) ∧ (¬e 27) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp)))))))

theorem eightReject51 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 2) ∧ (e 8)) ∨ ((¬e 1) ∧ (¬e 2) ∧ (¬e 8))) ∧ (((e 24) ∧ (e 25) ∧ (e 28)) ∨ ((¬e 24) ∧ (¬e 25) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))

theorem eightReject52 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 2) ∧ (e 8)) ∨ ((¬e 1) ∧ (¬e 2) ∧ (¬e 8))) ∧ (((e 19) ∧ (e 20) ∧ (e 23)) ∨ ((¬e 19) ∧ (¬e 20) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))

theorem eightReject53 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 2) ∧ (e 8)) ∨ ((¬e 1) ∧ (¬e 2) ∧ (¬e 8))) ∧ (((e 23) ∧ (e 25) ∧ (e 27)) ∨ ((¬e 23) ∧ (¬e 25) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))

theorem eightReject54 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 2) ∧ (e 8)) ∨ ((¬e 1) ∧ (¬e 2) ∧ (¬e 8))) ∧ (((e 19) ∧ (e 21) ∧ (e 24)) ∨ ((¬e 19) ∧ (¬e 21) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))

theorem eightReject55 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 2) ∧ (e 8)) ∨ ((¬e 1) ∧ (¬e 2) ∧ (¬e 8))) ∧ (((e 20) ∧ (e 21) ∧ (e 26)) ∨ ((¬e 20) ∧ (¬e 21) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))

theorem eightReject56 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 2) ∧ (e 8)) ∨ ((¬e 1) ∧ (¬e 2) ∧ (¬e 8))) ∧ (((e 23) ∧ (e 24) ∧ (e 26)) ∨ ((¬e 23) ∧ (¬e 24) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))

theorem eightReject57 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 2) ∧ (e 8)) ∨ ((¬e 1) ∧ (¬e 2) ∧ (¬e 8))) ∧ (((e 19) ∧ (e 22) ∧ (e 25)) ∨ ((¬e 19) ∧ (¬e 22) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))

theorem eightReject58 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 2) ∧ (e 8)) ∨ ((¬e 1) ∧ (¬e 2) ∧ (¬e 8))) ∧ (((e 20) ∧ (e 22) ∧ (e 27)) ∨ ((¬e 20) ∧ (¬e 22) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))

theorem eightReject59 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 2) ∧ (e 8)) ∨ ((¬e 1) ∧ (¬e 2) ∧ (¬e 8))) ∧ (((e 21) ∧ (e 22) ∧ (e 28)) ∨ ((¬e 21) ∧ (¬e 22) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))

theorem eightReject62 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 8) ∧ (e 10) ∧ (e 15)) ∨ ((¬e 8) ∧ (¬e 10) ∧ (¬e 15))) ∧ (((e 26) ∧ (e 27) ∧ (e 28)) ∨ ((¬e 26) ∧ (¬e 27) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))

theorem eightReject64 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 8) ∧ (e 11) ∧ (e 16)) ∨ ((¬e 8) ∧ (¬e 11) ∧ (¬e 16))) ∧ (((e 24) ∧ (e 25) ∧ (e 28)) ∨ ((¬e 24) ∧ (¬e 25) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hp))))))

theorem eightReject65 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 10) ∧ (e 11) ∧ (e 23)) ∨ ((¬e 10) ∧ (¬e 11) ∧ (¬e 23))) ∧ (((e 17) ∧ (e 18) ∧ (e 28)) ∨ ((¬e 17) ∧ (¬e 18) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp)))))))

theorem eightReject66 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 8) ∧ (e 10) ∧ (e 11) ∧ (e 15) ∧ (e 16) ∧ (e 23)) ∨ ((¬e 8) ∧ (¬e 10) ∧ (¬e 11) ∧ (¬e 15) ∧ (¬e 16) ∧ (¬e 23))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp))))))))

theorem eightReject68 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 8) ∧ (e 12) ∧ (e 17)) ∨ ((¬e 8) ∧ (¬e 12) ∧ (¬e 17))) ∧ (((e 23) ∧ (e 25) ∧ (e 27)) ∨ ((¬e 23) ∧ (¬e 25) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))

theorem eightReject69 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 10) ∧ (e 12) ∧ (e 24)) ∨ ((¬e 10) ∧ (¬e 12) ∧ (¬e 24))) ∧ (((e 16) ∧ (e 18) ∧ (e 27)) ∨ ((¬e 16) ∧ (¬e 18) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))

theorem eightReject70 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 8) ∧ (e 10) ∧ (e 12) ∧ (e 15) ∧ (e 17) ∧ (e 24)) ∨ ((¬e 8) ∧ (¬e 10) ∧ (¬e 12) ∧ (¬e 15) ∧ (¬e 17) ∧ (¬e 24))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))

theorem eightReject71 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 11) ∧ (e 12) ∧ (e 26)) ∨ ((¬e 11) ∧ (¬e 12) ∧ (¬e 26))) ∧ (((e 15) ∧ (e 18) ∧ (e 25)) ∨ ((¬e 15) ∧ (¬e 18) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))

theorem eightReject72 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 8) ∧ (e 11) ∧ (e 12) ∧ (e 16) ∧ (e 17) ∧ (e 26)) ∨ ((¬e 8) ∧ (¬e 11) ∧ (¬e 12) ∧ (¬e 16) ∧ (¬e 17) ∧ (¬e 26))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))

theorem eightReject75 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 8) ∧ (e 13) ∧ (e 18)) ∨ ((¬e 8) ∧ (¬e 13) ∧ (¬e 18))) ∧ (((e 23) ∧ (e 24) ∧ (e 26)) ∨ ((¬e 23) ∧ (¬e 24) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))

theorem eightReject76 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 10) ∧ (e 13) ∧ (e 25)) ∨ ((¬e 10) ∧ (¬e 13) ∧ (¬e 25))) ∧ (((e 16) ∧ (e 17) ∧ (e 26)) ∨ ((¬e 16) ∧ (¬e 17) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))

theorem eightReject77 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 8) ∧ (e 10) ∧ (e 13) ∧ (e 15) ∧ (e 18) ∧ (e 25)) ∨ ((¬e 8) ∧ (¬e 10) ∧ (¬e 13) ∧ (¬e 15) ∧ (¬e 18) ∧ (¬e 25))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))

theorem eightReject78 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 11) ∧ (e 13) ∧ (e 27)) ∨ ((¬e 11) ∧ (¬e 13) ∧ (¬e 27))) ∧ (((e 15) ∧ (e 17) ∧ (e 24)) ∨ ((¬e 15) ∧ (¬e 17) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))

theorem eightReject79 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 8) ∧ (e 11) ∧ (e 13) ∧ (e 16) ∧ (e 18) ∧ (e 27)) ∨ ((¬e 8) ∧ (¬e 11) ∧ (¬e 13) ∧ (¬e 16) ∧ (¬e 18) ∧ (¬e 27))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))))))))))))))))

theorem eightReject81 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 12) ∧ (e 13) ∧ (e 28)) ∨ ((¬e 12) ∧ (¬e 13) ∧ (¬e 28))) ∧ (((e 15) ∧ (e 16) ∧ (e 23)) ∨ ((¬e 15) ∧ (¬e 16) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp))))))))

theorem eightReject82 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 8) ∧ (e 12) ∧ (e 13) ∧ (e 17) ∧ (e 18) ∧ (e 28)) ∨ ((¬e 8) ∧ (¬e 12) ∧ (¬e 13) ∧ (¬e 17) ∧ (¬e 18) ∧ (¬e 28))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp)))))))))

theorem eightReject85 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 3) ∧ (e 9)) ∨ ((¬e 1) ∧ (¬e 3) ∧ (¬e 9))) ∧ (((e 26) ∧ (e 27) ∧ (e 28)) ∨ ((¬e 26) ∧ (¬e 27) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))

theorem eightReject86 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 3) ∧ (e 9)) ∨ ((¬e 1) ∧ (¬e 3) ∧ (¬e 9))) ∧ (((e 24) ∧ (e 25) ∧ (e 28)) ∨ ((¬e 24) ∧ (¬e 25) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))

theorem eightReject87 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 3) ∧ (e 9)) ∨ ((¬e 1) ∧ (¬e 3) ∧ (¬e 9))) ∧ (((e 15) ∧ (e 16) ∧ (e 23)) ∨ ((¬e 15) ∧ (¬e 16) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))

theorem eightReject88 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 3) ∧ (e 9)) ∨ ((¬e 1) ∧ (¬e 3) ∧ (¬e 9))) ∧ (((e 23) ∧ (e 25) ∧ (e 27)) ∨ ((¬e 23) ∧ (¬e 25) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))

theorem eightReject89 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 3) ∧ (e 9)) ∨ ((¬e 1) ∧ (¬e 3) ∧ (¬e 9))) ∧ (((e 15) ∧ (e 17) ∧ (e 24)) ∨ ((¬e 15) ∧ (¬e 17) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))

theorem eightReject90 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 3) ∧ (e 9)) ∨ ((¬e 1) ∧ (¬e 3) ∧ (¬e 9))) ∧ (((e 16) ∧ (e 17) ∧ (e 26)) ∨ ((¬e 16) ∧ (¬e 17) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))

theorem eightReject91 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 3) ∧ (e 9)) ∨ ((¬e 1) ∧ (¬e 3) ∧ (¬e 9))) ∧ (((e 23) ∧ (e 24) ∧ (e 26)) ∨ ((¬e 23) ∧ (¬e 24) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))

theorem eightReject92 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 3) ∧ (e 9)) ∨ ((¬e 1) ∧ (¬e 3) ∧ (¬e 9))) ∧ (((e 15) ∧ (e 18) ∧ (e 25)) ∨ ((¬e 15) ∧ (¬e 18) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))

theorem eightReject93 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 3) ∧ (e 9)) ∨ ((¬e 1) ∧ (¬e 3) ∧ (¬e 9))) ∧ (((e 16) ∧ (e 18) ∧ (e 27)) ∨ ((¬e 16) ∧ (¬e 18) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))

theorem eightReject94 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 3) ∧ (e 9)) ∨ ((¬e 1) ∧ (¬e 3) ∧ (¬e 9))) ∧ (((e 17) ∧ (e 18) ∧ (e 28)) ∨ ((¬e 17) ∧ (¬e 18) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))

theorem eightReject95 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 3) ∧ (e 14)) ∨ ((¬e 2) ∧ (¬e 3) ∧ (¬e 14))) ∧ (((e 26) ∧ (e 27) ∧ (e 28)) ∨ ((¬e 26) ∧ (¬e 27) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))))))))))))))))))

theorem eightReject96 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 3) ∧ (e 14)) ∨ ((¬e 2) ∧ (¬e 3) ∧ (¬e 14))) ∧ (((e 24) ∧ (e 25) ∧ (e 28)) ∨ ((¬e 24) ∧ (¬e 25) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hp))))))))

theorem eightReject97 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 3) ∧ (e 14)) ∨ ((¬e 2) ∧ (¬e 3) ∧ (¬e 14))) ∧ (((e 10) ∧ (e 11) ∧ (e 23)) ∨ ((¬e 10) ∧ (¬e 11) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp)))))))))

theorem eightReject98 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 3) ∧ (e 14)) ∨ ((¬e 2) ∧ (¬e 3) ∧ (¬e 14))) ∧ (((e 23) ∧ (e 25) ∧ (e 27)) ∨ ((¬e 23) ∧ (¬e 25) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp))))))))))

theorem eightReject99 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 3) ∧ (e 14)) ∨ ((¬e 2) ∧ (¬e 3) ∧ (¬e 14))) ∧ (((e 10) ∧ (e 12) ∧ (e 24)) ∨ ((¬e 10) ∧ (¬e 12) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))

theorem eightReject100 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 3) ∧ (e 14)) ∨ ((¬e 2) ∧ (¬e 3) ∧ (¬e 14))) ∧ (((e 11) ∧ (e 12) ∧ (e 26)) ∨ ((¬e 11) ∧ (¬e 12) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))

theorem eightReject101 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 3) ∧ (e 14)) ∨ ((¬e 2) ∧ (¬e 3) ∧ (¬e 14))) ∧ (((e 23) ∧ (e 24) ∧ (e 26)) ∨ ((¬e 23) ∧ (¬e 24) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))

theorem eightReject102 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 3) ∧ (e 14)) ∨ ((¬e 2) ∧ (¬e 3) ∧ (¬e 14))) ∧ (((e 10) ∧ (e 13) ∧ (e 25)) ∨ ((¬e 10) ∧ (¬e 13) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))

theorem eightReject103 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 3) ∧ (e 14)) ∨ ((¬e 2) ∧ (¬e 3) ∧ (¬e 14))) ∧ (((e 11) ∧ (e 13) ∧ (e 27)) ∨ ((¬e 11) ∧ (¬e 13) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))

theorem eightReject104 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 3) ∧ (e 14)) ∨ ((¬e 2) ∧ (¬e 3) ∧ (¬e 14))) ∧ (((e 12) ∧ (e 13) ∧ (e 28)) ∨ ((¬e 12) ∧ (¬e 13) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))

theorem eightReject105 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 1) ∧ (e 2) ∧ (e 3) ∧ (e 8) ∧ (e 9) ∧ (e 14)) ∨ ((¬e 1) ∧ (¬e 2) ∧ (¬e 3) ∧ (¬e 8) ∧ (¬e 9) ∧ (¬e 14))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))

theorem eightReject110 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 8) ∧ (e 9) ∧ (e 14)) ∨ ((¬e 8) ∧ (¬e 9) ∧ (¬e 14))) ∧ (((e 26) ∧ (e 27) ∧ (e 28)) ∨ ((¬e 26) ∧ (¬e 27) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))

theorem eightReject112 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 8) ∧ (e 11) ∧ (e 16)) ∨ ((¬e 8) ∧ (¬e 11) ∧ (¬e 16))) ∧ (((e 21) ∧ (e 22) ∧ (e 28)) ∨ ((¬e 21) ∧ (¬e 22) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hp)))))))))

theorem eightReject113 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 9) ∧ (e 11) ∧ (e 20)) ∨ ((¬e 9) ∧ (¬e 11) ∧ (¬e 20))) ∧ (((e 17) ∧ (e 18) ∧ (e 28)) ∨ ((¬e 17) ∧ (¬e 18) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp))))))))))

theorem eightReject114 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 8) ∧ (e 9) ∧ (e 11) ∧ (e 14) ∧ (e 16) ∧ (e 20)) ∨ ((¬e 8) ∧ (¬e 9) ∧ (¬e 11) ∧ (¬e 14) ∧ (¬e 16) ∧ (¬e 20))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp)))))))))))

theorem eightReject116 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 8) ∧ (e 12) ∧ (e 17)) ∨ ((¬e 8) ∧ (¬e 12) ∧ (¬e 17))) ∧ (((e 20) ∧ (e 22) ∧ (e 27)) ∨ ((¬e 20) ∧ (¬e 22) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))

theorem eightReject117 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 9) ∧ (e 12) ∧ (e 21)) ∨ ((¬e 9) ∧ (¬e 12) ∧ (¬e 21))) ∧ (((e 16) ∧ (e 18) ∧ (e 27)) ∨ ((¬e 16) ∧ (¬e 18) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))

theorem eightReject118 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 8) ∧ (e 9) ∧ (e 12) ∧ (e 14) ∧ (e 17) ∧ (e 21)) ∨ ((¬e 8) ∧ (¬e 9) ∧ (¬e 12) ∧ (¬e 14) ∧ (¬e 17) ∧ (¬e 21))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))

theorem eightReject119 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 11) ∧ (e 12) ∧ (e 26)) ∨ ((¬e 11) ∧ (¬e 12) ∧ (¬e 26))) ∧ (((e 14) ∧ (e 18) ∧ (e 22)) ∨ ((¬e 14) ∧ (¬e 18) ∧ (¬e 22)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))

theorem eightReject123 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 8) ∧ (e 13) ∧ (e 18)) ∨ ((¬e 8) ∧ (¬e 13) ∧ (¬e 18))) ∧ (((e 20) ∧ (e 21) ∧ (e 26)) ∨ ((¬e 20) ∧ (¬e 21) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))

theorem eightReject124 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 9) ∧ (e 13) ∧ (e 22)) ∨ ((¬e 9) ∧ (¬e 13) ∧ (¬e 22))) ∧ (((e 16) ∧ (e 17) ∧ (e 26)) ∨ ((¬e 16) ∧ (¬e 17) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))

theorem eightReject125 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 8) ∧ (e 9) ∧ (e 13) ∧ (e 14) ∧ (e 18) ∧ (e 22)) ∨ ((¬e 8) ∧ (¬e 9) ∧ (¬e 13) ∧ (¬e 14) ∧ (¬e 18) ∧ (¬e 22))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))

theorem eightReject126 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 11) ∧ (e 13) ∧ (e 27)) ∨ ((¬e 11) ∧ (¬e 13) ∧ (¬e 27))) ∧ (((e 14) ∧ (e 17) ∧ (e 21)) ∨ ((¬e 14) ∧ (¬e 17) ∧ (¬e 21)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))

theorem eightReject129 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 12) ∧ (e 13) ∧ (e 28)) ∨ ((¬e 12) ∧ (¬e 13) ∧ (¬e 28))) ∧ (((e 14) ∧ (e 16) ∧ (e 20)) ∨ ((¬e 14) ∧ (¬e 16) ∧ (¬e 20)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp)))))))))))

theorem eightReject133 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 4) ∧ (e 10)) ∨ ((¬e 1) ∧ (¬e 4) ∧ (¬e 10))) ∧ (((e 26) ∧ (e 27) ∧ (e 28)) ∨ ((¬e 26) ∧ (¬e 27) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))

theorem eightReject134 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 4) ∧ (e 10)) ∨ ((¬e 1) ∧ (¬e 4) ∧ (¬e 10))) ∧ (((e 21) ∧ (e 22) ∧ (e 28)) ∨ ((¬e 21) ∧ (¬e 22) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))

theorem eightReject135 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 4) ∧ (e 10)) ∨ ((¬e 1) ∧ (¬e 4) ∧ (¬e 10))) ∧ (((e 14) ∧ (e 16) ∧ (e 20)) ∨ ((¬e 14) ∧ (¬e 16) ∧ (¬e 20)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))

theorem eightReject136 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 4) ∧ (e 10)) ∨ ((¬e 1) ∧ (¬e 4) ∧ (¬e 10))) ∧ (((e 20) ∧ (e 22) ∧ (e 27)) ∨ ((¬e 20) ∧ (¬e 22) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))

theorem eightReject137 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 4) ∧ (e 10)) ∨ ((¬e 1) ∧ (¬e 4) ∧ (¬e 10))) ∧ (((e 14) ∧ (e 17) ∧ (e 21)) ∨ ((¬e 14) ∧ (¬e 17) ∧ (¬e 21)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))

theorem eightReject138 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 4) ∧ (e 10)) ∨ ((¬e 1) ∧ (¬e 4) ∧ (¬e 10))) ∧ (((e 16) ∧ (e 17) ∧ (e 26)) ∨ ((¬e 16) ∧ (¬e 17) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))

theorem eightReject139 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 4) ∧ (e 10)) ∨ ((¬e 1) ∧ (¬e 4) ∧ (¬e 10))) ∧ (((e 20) ∧ (e 21) ∧ (e 26)) ∨ ((¬e 20) ∧ (¬e 21) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))

theorem eightReject140 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 4) ∧ (e 10)) ∨ ((¬e 1) ∧ (¬e 4) ∧ (¬e 10))) ∧ (((e 14) ∧ (e 18) ∧ (e 22)) ∨ ((¬e 14) ∧ (¬e 18) ∧ (¬e 22)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))

theorem eightReject141 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 4) ∧ (e 10)) ∨ ((¬e 1) ∧ (¬e 4) ∧ (¬e 10))) ∧ (((e 16) ∧ (e 18) ∧ (e 27)) ∨ ((¬e 16) ∧ (¬e 18) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))

theorem eightReject142 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 4) ∧ (e 10)) ∨ ((¬e 1) ∧ (¬e 4) ∧ (¬e 10))) ∧ (((e 17) ∧ (e 18) ∧ (e 28)) ∨ ((¬e 17) ∧ (¬e 18) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))

theorem eightReject143 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 4) ∧ (e 15)) ∨ ((¬e 2) ∧ (¬e 4) ∧ (¬e 15))) ∧ (((e 26) ∧ (e 27) ∧ (e 28)) ∨ ((¬e 26) ∧ (¬e 27) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))))))))))))))))))))

theorem eightReject144 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 4) ∧ (e 15)) ∨ ((¬e 2) ∧ (¬e 4) ∧ (¬e 15))) ∧ (((e 21) ∧ (e 22) ∧ (e 28)) ∨ ((¬e 21) ∧ (¬e 22) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hp)))))))))))

theorem eightReject145 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 4) ∧ (e 15)) ∨ ((¬e 2) ∧ (¬e 4) ∧ (¬e 15))) ∧ (((e 9) ∧ (e 11) ∧ (e 20)) ∨ ((¬e 9) ∧ (¬e 11) ∧ (¬e 20)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp))))))))))))

theorem eightReject146 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 4) ∧ (e 15)) ∨ ((¬e 2) ∧ (¬e 4) ∧ (¬e 15))) ∧ (((e 20) ∧ (e 22) ∧ (e 27)) ∨ ((¬e 20) ∧ (¬e 22) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp)))))))))))))

theorem eightReject147 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 4) ∧ (e 15)) ∨ ((¬e 2) ∧ (¬e 4) ∧ (¬e 15))) ∧ (((e 9) ∧ (e 12) ∧ (e 21)) ∨ ((¬e 9) ∧ (¬e 12) ∧ (¬e 21)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))

theorem eightReject148 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 4) ∧ (e 15)) ∨ ((¬e 2) ∧ (¬e 4) ∧ (¬e 15))) ∧ (((e 11) ∧ (e 12) ∧ (e 26)) ∨ ((¬e 11) ∧ (¬e 12) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))

theorem eightReject149 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 4) ∧ (e 15)) ∨ ((¬e 2) ∧ (¬e 4) ∧ (¬e 15))) ∧ (((e 20) ∧ (e 21) ∧ (e 26)) ∨ ((¬e 20) ∧ (¬e 21) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))

theorem eightReject150 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 4) ∧ (e 15)) ∨ ((¬e 2) ∧ (¬e 4) ∧ (¬e 15))) ∧ (((e 9) ∧ (e 13) ∧ (e 22)) ∨ ((¬e 9) ∧ (¬e 13) ∧ (¬e 22)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))

theorem eightReject151 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 4) ∧ (e 15)) ∨ ((¬e 2) ∧ (¬e 4) ∧ (¬e 15))) ∧ (((e 11) ∧ (e 13) ∧ (e 27)) ∨ ((¬e 11) ∧ (¬e 13) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))

theorem eightReject152 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 4) ∧ (e 15)) ∨ ((¬e 2) ∧ (¬e 4) ∧ (¬e 15))) ∧ (((e 12) ∧ (e 13) ∧ (e 28)) ∨ ((¬e 12) ∧ (¬e 13) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))

theorem eightReject153 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 1) ∧ (e 2) ∧ (e 4) ∧ (e 8) ∧ (e 10) ∧ (e 15)) ∨ ((¬e 1) ∧ (¬e 2) ∧ (¬e 4) ∧ (¬e 8) ∧ (¬e 10) ∧ (¬e 15))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))

theorem eightReject156 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 4) ∧ (e 19)) ∨ ((¬e 3) ∧ (¬e 4) ∧ (¬e 19))) ∧ (((e 26) ∧ (e 27) ∧ (e 28)) ∨ ((¬e 26) ∧ (¬e 27) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))

theorem eightReject157 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 4) ∧ (e 19)) ∨ ((¬e 3) ∧ (¬e 4) ∧ (¬e 19))) ∧ (((e 17) ∧ (e 18) ∧ (e 28)) ∨ ((¬e 17) ∧ (¬e 18) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))

theorem eightReject158 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 4) ∧ (e 19)) ∨ ((¬e 3) ∧ (¬e 4) ∧ (¬e 19))) ∧ (((e 8) ∧ (e 11) ∧ (e 16)) ∨ ((¬e 8) ∧ (¬e 11) ∧ (¬e 16)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))

theorem eightReject159 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 4) ∧ (e 19)) ∨ ((¬e 3) ∧ (¬e 4) ∧ (¬e 19))) ∧ (((e 16) ∧ (e 18) ∧ (e 27)) ∨ ((¬e 16) ∧ (¬e 18) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))))))))))))))))))))))

theorem eightReject160 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 4) ∧ (e 19)) ∨ ((¬e 3) ∧ (¬e 4) ∧ (¬e 19))) ∧ (((e 8) ∧ (e 12) ∧ (e 17)) ∨ ((¬e 8) ∧ (¬e 12) ∧ (¬e 17)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hp))))))))))))

theorem eightReject161 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 4) ∧ (e 19)) ∨ ((¬e 3) ∧ (¬e 4) ∧ (¬e 19))) ∧ (((e 11) ∧ (e 12) ∧ (e 26)) ∨ ((¬e 11) ∧ (¬e 12) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp)))))))))))))

theorem eightReject162 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 4) ∧ (e 19)) ∨ ((¬e 3) ∧ (¬e 4) ∧ (¬e 19))) ∧ (((e 16) ∧ (e 17) ∧ (e 26)) ∨ ((¬e 16) ∧ (¬e 17) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp))))))))))))))

theorem eightReject163 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 4) ∧ (e 19)) ∨ ((¬e 3) ∧ (¬e 4) ∧ (¬e 19))) ∧ (((e 8) ∧ (e 13) ∧ (e 18)) ∨ ((¬e 8) ∧ (¬e 13) ∧ (¬e 18)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))

theorem eightReject164 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 4) ∧ (e 19)) ∨ ((¬e 3) ∧ (¬e 4) ∧ (¬e 19))) ∧ (((e 11) ∧ (e 13) ∧ (e 27)) ∨ ((¬e 11) ∧ (¬e 13) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))

theorem eightReject165 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 4) ∧ (e 19)) ∨ ((¬e 3) ∧ (¬e 4) ∧ (¬e 19))) ∧ (((e 12) ∧ (e 13) ∧ (e 28)) ∨ ((¬e 12) ∧ (¬e 13) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))

theorem eightReject166 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 1) ∧ (e 3) ∧ (e 4) ∧ (e 9) ∧ (e 10) ∧ (e 19)) ∨ ((¬e 1) ∧ (¬e 3) ∧ (¬e 4) ∧ (¬e 9) ∧ (¬e 10) ∧ (¬e 19))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))

theorem eightReject169 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 2) ∧ (e 3) ∧ (e 4) ∧ (e 14) ∧ (e 15) ∧ (e 19)) ∨ ((¬e 2) ∧ (¬e 3) ∧ (¬e 4) ∧ (¬e 14) ∧ (¬e 15) ∧ (¬e 19))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))

theorem eightReject174 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 8) ∧ (e 9) ∧ (e 14)) ∨ ((¬e 8) ∧ (¬e 9) ∧ (¬e 14))) ∧ (((e 24) ∧ (e 25) ∧ (e 28)) ∨ ((¬e 24) ∧ (¬e 25) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))

theorem eightReject176 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 8) ∧ (e 10) ∧ (e 15)) ∨ ((¬e 8) ∧ (¬e 10) ∧ (¬e 15))) ∧ (((e 21) ∧ (e 22) ∧ (e 28)) ∨ ((¬e 21) ∧ (¬e 22) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hp)))))))))))))

theorem eightReject177 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 9) ∧ (e 10) ∧ (e 19)) ∨ ((¬e 9) ∧ (¬e 10) ∧ (¬e 19))) ∧ (((e 17) ∧ (e 18) ∧ (e 28)) ∨ ((¬e 17) ∧ (¬e 18) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp))))))))))))))

theorem eightReject178 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 8) ∧ (e 9) ∧ (e 10) ∧ (e 14) ∧ (e 15) ∧ (e 19)) ∨ ((¬e 8) ∧ (¬e 9) ∧ (¬e 10) ∧ (¬e 14) ∧ (¬e 15) ∧ (¬e 19))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp)))))))))))))))

theorem eightReject180 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 8) ∧ (e 12) ∧ (e 17)) ∨ ((¬e 8) ∧ (¬e 12) ∧ (¬e 17))) ∧ (((e 19) ∧ (e 22) ∧ (e 25)) ∨ ((¬e 19) ∧ (¬e 22) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))

theorem eightReject181 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 9) ∧ (e 12) ∧ (e 21)) ∨ ((¬e 9) ∧ (¬e 12) ∧ (¬e 21))) ∧ (((e 15) ∧ (e 18) ∧ (e 25)) ∨ ((¬e 15) ∧ (¬e 18) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))

theorem eightReject183 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 10) ∧ (e 12) ∧ (e 24)) ∨ ((¬e 10) ∧ (¬e 12) ∧ (¬e 24))) ∧ (((e 14) ∧ (e 18) ∧ (e 22)) ∨ ((¬e 14) ∧ (¬e 18) ∧ (¬e 22)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))

theorem eightReject187 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 8) ∧ (e 13) ∧ (e 18)) ∨ ((¬e 8) ∧ (¬e 13) ∧ (¬e 18))) ∧ (((e 19) ∧ (e 21) ∧ (e 24)) ∨ ((¬e 19) ∧ (¬e 21) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))

theorem eightReject188 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 9) ∧ (e 13) ∧ (e 22)) ∨ ((¬e 9) ∧ (¬e 13) ∧ (¬e 22))) ∧ (((e 15) ∧ (e 17) ∧ (e 24)) ∨ ((¬e 15) ∧ (¬e 17) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))

theorem eightReject190 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 10) ∧ (e 13) ∧ (e 25)) ∨ ((¬e 10) ∧ (¬e 13) ∧ (¬e 25))) ∧ (((e 14) ∧ (e 17) ∧ (e 21)) ∨ ((¬e 14) ∧ (¬e 17) ∧ (¬e 21)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))

theorem eightReject193 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 12) ∧ (e 13) ∧ (e 28)) ∨ ((¬e 12) ∧ (¬e 13) ∧ (¬e 28))) ∧ (((e 14) ∧ (e 15) ∧ (e 19)) ∨ ((¬e 14) ∧ (¬e 15) ∧ (¬e 19)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp)))))))))))))))

theorem eightReject197 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 5) ∧ (e 11)) ∨ ((¬e 1) ∧ (¬e 5) ∧ (¬e 11))) ∧ (((e 24) ∧ (e 25) ∧ (e 28)) ∨ ((¬e 24) ∧ (¬e 25) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))

theorem eightReject198 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 5) ∧ (e 11)) ∨ ((¬e 1) ∧ (¬e 5) ∧ (¬e 11))) ∧ (((e 21) ∧ (e 22) ∧ (e 28)) ∨ ((¬e 21) ∧ (¬e 22) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))

theorem eightReject199 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 5) ∧ (e 11)) ∨ ((¬e 1) ∧ (¬e 5) ∧ (¬e 11))) ∧ (((e 14) ∧ (e 15) ∧ (e 19)) ∨ ((¬e 14) ∧ (¬e 15) ∧ (¬e 19)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))

theorem eightReject200 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 5) ∧ (e 11)) ∨ ((¬e 1) ∧ (¬e 5) ∧ (¬e 11))) ∧ (((e 19) ∧ (e 22) ∧ (e 25)) ∨ ((¬e 19) ∧ (¬e 22) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))

theorem eightReject201 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 5) ∧ (e 11)) ∨ ((¬e 1) ∧ (¬e 5) ∧ (¬e 11))) ∧ (((e 14) ∧ (e 17) ∧ (e 21)) ∨ ((¬e 14) ∧ (¬e 17) ∧ (¬e 21)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))

theorem eightReject202 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 5) ∧ (e 11)) ∨ ((¬e 1) ∧ (¬e 5) ∧ (¬e 11))) ∧ (((e 15) ∧ (e 17) ∧ (e 24)) ∨ ((¬e 15) ∧ (¬e 17) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))

theorem eightReject203 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 5) ∧ (e 11)) ∨ ((¬e 1) ∧ (¬e 5) ∧ (¬e 11))) ∧ (((e 19) ∧ (e 21) ∧ (e 24)) ∨ ((¬e 19) ∧ (¬e 21) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))

theorem eightReject204 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 5) ∧ (e 11)) ∨ ((¬e 1) ∧ (¬e 5) ∧ (¬e 11))) ∧ (((e 14) ∧ (e 18) ∧ (e 22)) ∨ ((¬e 14) ∧ (¬e 18) ∧ (¬e 22)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))

theorem eightReject205 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 5) ∧ (e 11)) ∨ ((¬e 1) ∧ (¬e 5) ∧ (¬e 11))) ∧ (((e 15) ∧ (e 18) ∧ (e 25)) ∨ ((¬e 15) ∧ (¬e 18) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))

theorem eightReject206 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 5) ∧ (e 11)) ∨ ((¬e 1) ∧ (¬e 5) ∧ (¬e 11))) ∧ (((e 17) ∧ (e 18) ∧ (e 28)) ∨ ((¬e 17) ∧ (¬e 18) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))

theorem eightReject207 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 5) ∧ (e 16)) ∨ ((¬e 2) ∧ (¬e 5) ∧ (¬e 16))) ∧ (((e 24) ∧ (e 25) ∧ (e 28)) ∨ ((¬e 24) ∧ (¬e 25) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))))))))))))))))))))))))

theorem eightReject208 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 5) ∧ (e 16)) ∨ ((¬e 2) ∧ (¬e 5) ∧ (¬e 16))) ∧ (((e 21) ∧ (e 22) ∧ (e 28)) ∨ ((¬e 21) ∧ (¬e 22) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hp)))))))))))))))

theorem eightReject209 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 5) ∧ (e 16)) ∨ ((¬e 2) ∧ (¬e 5) ∧ (¬e 16))) ∧ (((e 9) ∧ (e 10) ∧ (e 19)) ∨ ((¬e 9) ∧ (¬e 10) ∧ (¬e 19)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp))))))))))))))))

theorem eightReject210 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 5) ∧ (e 16)) ∨ ((¬e 2) ∧ (¬e 5) ∧ (¬e 16))) ∧ (((e 19) ∧ (e 22) ∧ (e 25)) ∨ ((¬e 19) ∧ (¬e 22) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp)))))))))))))))))

theorem eightReject211 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 5) ∧ (e 16)) ∨ ((¬e 2) ∧ (¬e 5) ∧ (¬e 16))) ∧ (((e 9) ∧ (e 12) ∧ (e 21)) ∨ ((¬e 9) ∧ (¬e 12) ∧ (¬e 21)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))

theorem eightReject212 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 5) ∧ (e 16)) ∨ ((¬e 2) ∧ (¬e 5) ∧ (¬e 16))) ∧ (((e 10) ∧ (e 12) ∧ (e 24)) ∨ ((¬e 10) ∧ (¬e 12) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))

theorem eightReject213 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 5) ∧ (e 16)) ∨ ((¬e 2) ∧ (¬e 5) ∧ (¬e 16))) ∧ (((e 19) ∧ (e 21) ∧ (e 24)) ∨ ((¬e 19) ∧ (¬e 21) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))

theorem eightReject214 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 5) ∧ (e 16)) ∨ ((¬e 2) ∧ (¬e 5) ∧ (¬e 16))) ∧ (((e 9) ∧ (e 13) ∧ (e 22)) ∨ ((¬e 9) ∧ (¬e 13) ∧ (¬e 22)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))

theorem eightReject215 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 5) ∧ (e 16)) ∨ ((¬e 2) ∧ (¬e 5) ∧ (¬e 16))) ∧ (((e 10) ∧ (e 13) ∧ (e 25)) ∨ ((¬e 10) ∧ (¬e 13) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))

theorem eightReject216 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 5) ∧ (e 16)) ∨ ((¬e 2) ∧ (¬e 5) ∧ (¬e 16))) ∧ (((e 12) ∧ (e 13) ∧ (e 28)) ∨ ((¬e 12) ∧ (¬e 13) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))

theorem eightReject217 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 1) ∧ (e 2) ∧ (e 5) ∧ (e 8) ∧ (e 11) ∧ (e 16)) ∨ ((¬e 1) ∧ (¬e 2) ∧ (¬e 5) ∧ (¬e 8) ∧ (¬e 11) ∧ (¬e 16))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))

theorem eightReject220 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 5) ∧ (e 20)) ∨ ((¬e 3) ∧ (¬e 5) ∧ (¬e 20))) ∧ (((e 24) ∧ (e 25) ∧ (e 28)) ∨ ((¬e 24) ∧ (¬e 25) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))

theorem eightReject221 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 5) ∧ (e 20)) ∨ ((¬e 3) ∧ (¬e 5) ∧ (¬e 20))) ∧ (((e 17) ∧ (e 18) ∧ (e 28)) ∨ ((¬e 17) ∧ (¬e 18) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))

theorem eightReject222 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 5) ∧ (e 20)) ∨ ((¬e 3) ∧ (¬e 5) ∧ (¬e 20))) ∧ (((e 8) ∧ (e 10) ∧ (e 15)) ∨ ((¬e 8) ∧ (¬e 10) ∧ (¬e 15)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))

theorem eightReject223 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 5) ∧ (e 20)) ∨ ((¬e 3) ∧ (¬e 5) ∧ (¬e 20))) ∧ (((e 15) ∧ (e 18) ∧ (e 25)) ∨ ((¬e 15) ∧ (¬e 18) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))))))))))))))))))))))))))

theorem eightReject224 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 5) ∧ (e 20)) ∨ ((¬e 3) ∧ (¬e 5) ∧ (¬e 20))) ∧ (((e 8) ∧ (e 12) ∧ (e 17)) ∨ ((¬e 8) ∧ (¬e 12) ∧ (¬e 17)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hp))))))))))))))))

theorem eightReject225 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 5) ∧ (e 20)) ∨ ((¬e 3) ∧ (¬e 5) ∧ (¬e 20))) ∧ (((e 10) ∧ (e 12) ∧ (e 24)) ∨ ((¬e 10) ∧ (¬e 12) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp)))))))))))))))))

theorem eightReject226 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 5) ∧ (e 20)) ∨ ((¬e 3) ∧ (¬e 5) ∧ (¬e 20))) ∧ (((e 15) ∧ (e 17) ∧ (e 24)) ∨ ((¬e 15) ∧ (¬e 17) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp))))))))))))))))))

theorem eightReject227 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 5) ∧ (e 20)) ∨ ((¬e 3) ∧ (¬e 5) ∧ (¬e 20))) ∧ (((e 8) ∧ (e 13) ∧ (e 18)) ∨ ((¬e 8) ∧ (¬e 13) ∧ (¬e 18)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))

theorem eightReject228 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 5) ∧ (e 20)) ∨ ((¬e 3) ∧ (¬e 5) ∧ (¬e 20))) ∧ (((e 10) ∧ (e 13) ∧ (e 25)) ∨ ((¬e 10) ∧ (¬e 13) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))

theorem eightReject229 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 5) ∧ (e 20)) ∨ ((¬e 3) ∧ (¬e 5) ∧ (¬e 20))) ∧ (((e 12) ∧ (e 13) ∧ (e 28)) ∨ ((¬e 12) ∧ (¬e 13) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))

theorem eightReject230 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 1) ∧ (e 3) ∧ (e 5) ∧ (e 9) ∧ (e 11) ∧ (e 20)) ∨ ((¬e 1) ∧ (¬e 3) ∧ (¬e 5) ∧ (¬e 9) ∧ (¬e 11) ∧ (¬e 20))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))

theorem eightReject233 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 2) ∧ (e 3) ∧ (e 5) ∧ (e 14) ∧ (e 16) ∧ (e 20)) ∨ ((¬e 2) ∧ (¬e 3) ∧ (¬e 5) ∧ (¬e 14) ∧ (¬e 16) ∧ (¬e 20))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))

theorem eightReject236 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 5) ∧ (e 23)) ∨ ((¬e 4) ∧ (¬e 5) ∧ (¬e 23))) ∧ (((e 21) ∧ (e 22) ∧ (e 28)) ∨ ((¬e 21) ∧ (¬e 22) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))

theorem eightReject237 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 5) ∧ (e 23)) ∨ ((¬e 4) ∧ (¬e 5) ∧ (¬e 23))) ∧ (((e 17) ∧ (e 18) ∧ (e 28)) ∨ ((¬e 17) ∧ (¬e 18) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))

theorem eightReject238 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 5) ∧ (e 23)) ∨ ((¬e 4) ∧ (¬e 5) ∧ (¬e 23))) ∧ (((e 8) ∧ (e 9) ∧ (e 14)) ∨ ((¬e 8) ∧ (¬e 9) ∧ (¬e 14)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))

theorem eightReject239 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 5) ∧ (e 23)) ∨ ((¬e 4) ∧ (¬e 5) ∧ (¬e 23))) ∧ (((e 14) ∧ (e 18) ∧ (e 22)) ∨ ((¬e 14) ∧ (¬e 18) ∧ (¬e 22)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))))))))))))))))))))))))))

theorem eightReject240 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 5) ∧ (e 23)) ∨ ((¬e 4) ∧ (¬e 5) ∧ (¬e 23))) ∧ (((e 8) ∧ (e 12) ∧ (e 17)) ∨ ((¬e 8) ∧ (¬e 12) ∧ (¬e 17)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hp)))))))))))))))))

theorem eightReject241 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 5) ∧ (e 23)) ∨ ((¬e 4) ∧ (¬e 5) ∧ (¬e 23))) ∧ (((e 9) ∧ (e 12) ∧ (e 21)) ∨ ((¬e 9) ∧ (¬e 12) ∧ (¬e 21)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp))))))))))))))))))

theorem eightReject242 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 5) ∧ (e 23)) ∨ ((¬e 4) ∧ (¬e 5) ∧ (¬e 23))) ∧ (((e 14) ∧ (e 17) ∧ (e 21)) ∨ ((¬e 14) ∧ (¬e 17) ∧ (¬e 21)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))

theorem eightReject243 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 5) ∧ (e 23)) ∨ ((¬e 4) ∧ (¬e 5) ∧ (¬e 23))) ∧ (((e 8) ∧ (e 13) ∧ (e 18)) ∨ ((¬e 8) ∧ (¬e 13) ∧ (¬e 18)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))

theorem eightReject244 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 5) ∧ (e 23)) ∨ ((¬e 4) ∧ (¬e 5) ∧ (¬e 23))) ∧ (((e 9) ∧ (e 13) ∧ (e 22)) ∨ ((¬e 9) ∧ (¬e 13) ∧ (¬e 22)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))

theorem eightReject245 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 5) ∧ (e 23)) ∨ ((¬e 4) ∧ (¬e 5) ∧ (¬e 23))) ∧ (((e 12) ∧ (e 13) ∧ (e 28)) ∨ ((¬e 12) ∧ (¬e 13) ∧ (¬e 28)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))

theorem eightReject246 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 1) ∧ (e 4) ∧ (e 5) ∧ (e 10) ∧ (e 11) ∧ (e 23)) ∨ ((¬e 1) ∧ (¬e 4) ∧ (¬e 5) ∧ (¬e 10) ∧ (¬e 11) ∧ (¬e 23))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))

theorem eightReject249 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 2) ∧ (e 4) ∧ (e 5) ∧ (e 15) ∧ (e 16) ∧ (e 23)) ∨ ((¬e 2) ∧ (¬e 4) ∧ (¬e 5) ∧ (¬e 15) ∧ (¬e 16) ∧ (¬e 23))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))

theorem eightReject252 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 3) ∧ (e 4) ∧ (e 5) ∧ (e 19) ∧ (e 20) ∧ (e 23)) ∨ ((¬e 3) ∧ (¬e 4) ∧ (¬e 5) ∧ (¬e 19) ∧ (¬e 20) ∧ (¬e 23))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))

theorem eightReject257 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 8) ∧ (e 9) ∧ (e 14)) ∨ ((¬e 8) ∧ (¬e 9) ∧ (¬e 14))) ∧ (((e 23) ∧ (e 25) ∧ (e 27)) ∨ ((¬e 23) ∧ (¬e 25) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp)))))))))))))))))))

theorem eightReject259 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 8) ∧ (e 10) ∧ (e 15)) ∨ ((¬e 8) ∧ (¬e 10) ∧ (¬e 15))) ∧ (((e 20) ∧ (e 22) ∧ (e 27)) ∨ ((¬e 20) ∧ (¬e 22) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))

theorem eightReject260 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 9) ∧ (e 10) ∧ (e 19)) ∨ ((¬e 9) ∧ (¬e 10) ∧ (¬e 19))) ∧ (((e 16) ∧ (e 18) ∧ (e 27)) ∨ ((¬e 16) ∧ (¬e 18) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))

theorem eightReject263 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 8) ∧ (e 11) ∧ (e 16)) ∨ ((¬e 8) ∧ (¬e 11) ∧ (¬e 16))) ∧ (((e 19) ∧ (e 22) ∧ (e 25)) ∨ ((¬e 19) ∧ (¬e 22) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))

theorem eightReject264 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 9) ∧ (e 11) ∧ (e 20)) ∨ ((¬e 9) ∧ (¬e 11) ∧ (¬e 20))) ∧ (((e 15) ∧ (e 18) ∧ (e 25)) ∨ ((¬e 15) ∧ (¬e 18) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))

theorem eightReject266 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 10) ∧ (e 11) ∧ (e 23)) ∨ ((¬e 10) ∧ (¬e 11) ∧ (¬e 23))) ∧ (((e 14) ∧ (e 18) ∧ (e 22)) ∨ ((¬e 14) ∧ (¬e 18) ∧ (¬e 22)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))

theorem eightReject270 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 8) ∧ (e 13) ∧ (e 18)) ∨ ((¬e 8) ∧ (¬e 13) ∧ (¬e 18))) ∧ (((e 19) ∧ (e 20) ∧ (e 23)) ∨ ((¬e 19) ∧ (¬e 20) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))

theorem eightReject271 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 9) ∧ (e 13) ∧ (e 22)) ∨ ((¬e 9) ∧ (¬e 13) ∧ (¬e 22))) ∧ (((e 15) ∧ (e 16) ∧ (e 23)) ∨ ((¬e 15) ∧ (¬e 16) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))))))))))))))))))))))))))))

theorem eightReject273 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 10) ∧ (e 13) ∧ (e 25)) ∨ ((¬e 10) ∧ (¬e 13) ∧ (¬e 25))) ∧ (((e 14) ∧ (e 16) ∧ (e 20)) ∨ ((¬e 14) ∧ (¬e 16) ∧ (¬e 20)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp))))))))))))))))))))

theorem eightReject276 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 11) ∧ (e 13) ∧ (e 27)) ∨ ((¬e 11) ∧ (¬e 13) ∧ (¬e 27))) ∧ (((e 14) ∧ (e 15) ∧ (e 19)) ∨ ((¬e 14) ∧ (¬e 15) ∧ (¬e 19)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))

theorem eightReject280 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 6) ∧ (e 12)) ∨ ((¬e 1) ∧ (¬e 6) ∧ (¬e 12))) ∧ (((e 23) ∧ (e 25) ∧ (e 27)) ∨ ((¬e 23) ∧ (¬e 25) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))

theorem eightReject281 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 6) ∧ (e 12)) ∨ ((¬e 1) ∧ (¬e 6) ∧ (¬e 12))) ∧ (((e 20) ∧ (e 22) ∧ (e 27)) ∨ ((¬e 20) ∧ (¬e 22) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))

theorem eightReject282 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 6) ∧ (e 12)) ∨ ((¬e 1) ∧ (¬e 6) ∧ (¬e 12))) ∧ (((e 14) ∧ (e 15) ∧ (e 19)) ∨ ((¬e 14) ∧ (¬e 15) ∧ (¬e 19)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))

theorem eightReject283 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 6) ∧ (e 12)) ∨ ((¬e 1) ∧ (¬e 6) ∧ (¬e 12))) ∧ (((e 19) ∧ (e 22) ∧ (e 25)) ∨ ((¬e 19) ∧ (¬e 22) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))

theorem eightReject284 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 6) ∧ (e 12)) ∨ ((¬e 1) ∧ (¬e 6) ∧ (¬e 12))) ∧ (((e 14) ∧ (e 16) ∧ (e 20)) ∨ ((¬e 14) ∧ (¬e 16) ∧ (¬e 20)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))

theorem eightReject285 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 6) ∧ (e 12)) ∨ ((¬e 1) ∧ (¬e 6) ∧ (¬e 12))) ∧ (((e 15) ∧ (e 16) ∧ (e 23)) ∨ ((¬e 15) ∧ (¬e 16) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))

theorem eightReject286 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 6) ∧ (e 12)) ∨ ((¬e 1) ∧ (¬e 6) ∧ (¬e 12))) ∧ (((e 19) ∧ (e 20) ∧ (e 23)) ∨ ((¬e 19) ∧ (¬e 20) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))

theorem eightReject287 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 6) ∧ (e 12)) ∨ ((¬e 1) ∧ (¬e 6) ∧ (¬e 12))) ∧ (((e 14) ∧ (e 18) ∧ (e 22)) ∨ ((¬e 14) ∧ (¬e 18) ∧ (¬e 22)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))))))))))))))))))))))))))))))

theorem eightReject288 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 6) ∧ (e 12)) ∨ ((¬e 1) ∧ (¬e 6) ∧ (¬e 12))) ∧ (((e 15) ∧ (e 18) ∧ (e 25)) ∨ ((¬e 15) ∧ (¬e 18) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hp))))))))))))))))))))

theorem eightReject289 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 6) ∧ (e 12)) ∨ ((¬e 1) ∧ (¬e 6) ∧ (¬e 12))) ∧ (((e 16) ∧ (e 18) ∧ (e 27)) ∨ ((¬e 16) ∧ (¬e 18) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp)))))))))))))))))))))

theorem eightReject290 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 6) ∧ (e 17)) ∨ ((¬e 2) ∧ (¬e 6) ∧ (¬e 17))) ∧ (((e 23) ∧ (e 25) ∧ (e 27)) ∨ ((¬e 23) ∧ (¬e 25) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))

theorem eightReject291 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 6) ∧ (e 17)) ∨ ((¬e 2) ∧ (¬e 6) ∧ (¬e 17))) ∧ (((e 20) ∧ (e 22) ∧ (e 27)) ∨ ((¬e 20) ∧ (¬e 22) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))

theorem eightReject292 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 6) ∧ (e 17)) ∨ ((¬e 2) ∧ (¬e 6) ∧ (¬e 17))) ∧ (((e 9) ∧ (e 10) ∧ (e 19)) ∨ ((¬e 9) ∧ (¬e 10) ∧ (¬e 19)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))

theorem eightReject293 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 6) ∧ (e 17)) ∨ ((¬e 2) ∧ (¬e 6) ∧ (¬e 17))) ∧ (((e 19) ∧ (e 22) ∧ (e 25)) ∨ ((¬e 19) ∧ (¬e 22) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))

theorem eightReject294 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 6) ∧ (e 17)) ∨ ((¬e 2) ∧ (¬e 6) ∧ (¬e 17))) ∧ (((e 9) ∧ (e 11) ∧ (e 20)) ∨ ((¬e 9) ∧ (¬e 11) ∧ (¬e 20)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))

theorem eightReject295 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 6) ∧ (e 17)) ∨ ((¬e 2) ∧ (¬e 6) ∧ (¬e 17))) ∧ (((e 10) ∧ (e 11) ∧ (e 23)) ∨ ((¬e 10) ∧ (¬e 11) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))

theorem eightReject296 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 6) ∧ (e 17)) ∨ ((¬e 2) ∧ (¬e 6) ∧ (¬e 17))) ∧ (((e 19) ∧ (e 20) ∧ (e 23)) ∨ ((¬e 19) ∧ (¬e 20) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))

theorem eightReject297 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 6) ∧ (e 17)) ∨ ((¬e 2) ∧ (¬e 6) ∧ (¬e 17))) ∧ (((e 9) ∧ (e 13) ∧ (e 22)) ∨ ((¬e 9) ∧ (¬e 13) ∧ (¬e 22)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))

theorem eightReject298 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 6) ∧ (e 17)) ∨ ((¬e 2) ∧ (¬e 6) ∧ (¬e 17))) ∧ (((e 10) ∧ (e 13) ∧ (e 25)) ∨ ((¬e 10) ∧ (¬e 13) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))

theorem eightReject299 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 6) ∧ (e 17)) ∨ ((¬e 2) ∧ (¬e 6) ∧ (¬e 17))) ∧ (((e 11) ∧ (e 13) ∧ (e 27)) ∨ ((¬e 11) ∧ (¬e 13) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))

theorem eightReject300 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 1) ∧ (e 2) ∧ (e 6) ∧ (e 8) ∧ (e 12) ∧ (e 17)) ∨ ((¬e 1) ∧ (¬e 2) ∧ (¬e 6) ∧ (¬e 8) ∧ (¬e 12) ∧ (¬e 17))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))

theorem eightReject303 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 6) ∧ (e 21)) ∨ ((¬e 3) ∧ (¬e 6) ∧ (¬e 21))) ∧ (((e 23) ∧ (e 25) ∧ (e 27)) ∨ ((¬e 23) ∧ (¬e 25) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))))))))))))))))))))))))))))))

theorem eightReject304 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 6) ∧ (e 21)) ∨ ((¬e 3) ∧ (¬e 6) ∧ (¬e 21))) ∧ (((e 16) ∧ (e 18) ∧ (e 27)) ∨ ((¬e 16) ∧ (¬e 18) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hp)))))))))))))))))))))

theorem eightReject305 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 6) ∧ (e 21)) ∨ ((¬e 3) ∧ (¬e 6) ∧ (¬e 21))) ∧ (((e 8) ∧ (e 10) ∧ (e 15)) ∨ ((¬e 8) ∧ (¬e 10) ∧ (¬e 15)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp))))))))))))))))))))))

theorem eightReject306 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 6) ∧ (e 21)) ∨ ((¬e 3) ∧ (¬e 6) ∧ (¬e 21))) ∧ (((e 15) ∧ (e 18) ∧ (e 25)) ∨ ((¬e 15) ∧ (¬e 18) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))

theorem eightReject307 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 6) ∧ (e 21)) ∨ ((¬e 3) ∧ (¬e 6) ∧ (¬e 21))) ∧ (((e 8) ∧ (e 11) ∧ (e 16)) ∨ ((¬e 8) ∧ (¬e 11) ∧ (¬e 16)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))

theorem eightReject308 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 6) ∧ (e 21)) ∨ ((¬e 3) ∧ (¬e 6) ∧ (¬e 21))) ∧ (((e 10) ∧ (e 11) ∧ (e 23)) ∨ ((¬e 10) ∧ (¬e 11) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))

theorem eightReject309 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 6) ∧ (e 21)) ∨ ((¬e 3) ∧ (¬e 6) ∧ (¬e 21))) ∧ (((e 15) ∧ (e 16) ∧ (e 23)) ∨ ((¬e 15) ∧ (¬e 16) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))

theorem eightReject310 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 6) ∧ (e 21)) ∨ ((¬e 3) ∧ (¬e 6) ∧ (¬e 21))) ∧ (((e 8) ∧ (e 13) ∧ (e 18)) ∨ ((¬e 8) ∧ (¬e 13) ∧ (¬e 18)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))

theorem eightReject311 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 6) ∧ (e 21)) ∨ ((¬e 3) ∧ (¬e 6) ∧ (¬e 21))) ∧ (((e 10) ∧ (e 13) ∧ (e 25)) ∨ ((¬e 10) ∧ (¬e 13) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))

theorem eightReject312 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 6) ∧ (e 21)) ∨ ((¬e 3) ∧ (¬e 6) ∧ (¬e 21))) ∧ (((e 11) ∧ (e 13) ∧ (e 27)) ∨ ((¬e 11) ∧ (¬e 13) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))

theorem eightReject313 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 1) ∧ (e 3) ∧ (e 6) ∧ (e 9) ∧ (e 12) ∧ (e 21)) ∨ ((¬e 1) ∧ (¬e 3) ∧ (¬e 6) ∧ (¬e 9) ∧ (¬e 12) ∧ (¬e 21))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))

theorem eightReject316 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 2) ∧ (e 3) ∧ (e 6) ∧ (e 14) ∧ (e 17) ∧ (e 21)) ∨ ((¬e 2) ∧ (¬e 3) ∧ (¬e 6) ∧ (¬e 14) ∧ (¬e 17) ∧ (¬e 21))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))

theorem eightReject319 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 6) ∧ (e 24)) ∨ ((¬e 4) ∧ (¬e 6) ∧ (¬e 24))) ∧ (((e 20) ∧ (e 22) ∧ (e 27)) ∨ ((¬e 20) ∧ (¬e 22) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))))))))))))))))))))))))))))))))

theorem eightReject320 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 6) ∧ (e 24)) ∨ ((¬e 4) ∧ (¬e 6) ∧ (¬e 24))) ∧ (((e 16) ∧ (e 18) ∧ (e 27)) ∨ ((¬e 16) ∧ (¬e 18) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hp))))))))))))))))))))))

theorem eightReject321 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 6) ∧ (e 24)) ∨ ((¬e 4) ∧ (¬e 6) ∧ (¬e 24))) ∧ (((e 8) ∧ (e 9) ∧ (e 14)) ∨ ((¬e 8) ∧ (¬e 9) ∧ (¬e 14)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp)))))))))))))))))))))))

theorem eightReject322 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 6) ∧ (e 24)) ∨ ((¬e 4) ∧ (¬e 6) ∧ (¬e 24))) ∧ (((e 14) ∧ (e 18) ∧ (e 22)) ∨ ((¬e 14) ∧ (¬e 18) ∧ (¬e 22)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))

theorem eightReject323 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 6) ∧ (e 24)) ∨ ((¬e 4) ∧ (¬e 6) ∧ (¬e 24))) ∧ (((e 8) ∧ (e 11) ∧ (e 16)) ∨ ((¬e 8) ∧ (¬e 11) ∧ (¬e 16)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))

theorem eightReject324 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 6) ∧ (e 24)) ∨ ((¬e 4) ∧ (¬e 6) ∧ (¬e 24))) ∧ (((e 9) ∧ (e 11) ∧ (e 20)) ∨ ((¬e 9) ∧ (¬e 11) ∧ (¬e 20)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))

theorem eightReject325 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 6) ∧ (e 24)) ∨ ((¬e 4) ∧ (¬e 6) ∧ (¬e 24))) ∧ (((e 14) ∧ (e 16) ∧ (e 20)) ∨ ((¬e 14) ∧ (¬e 16) ∧ (¬e 20)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))

theorem eightReject326 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 6) ∧ (e 24)) ∨ ((¬e 4) ∧ (¬e 6) ∧ (¬e 24))) ∧ (((e 8) ∧ (e 13) ∧ (e 18)) ∨ ((¬e 8) ∧ (¬e 13) ∧ (¬e 18)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))

theorem eightReject327 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 6) ∧ (e 24)) ∨ ((¬e 4) ∧ (¬e 6) ∧ (¬e 24))) ∧ (((e 9) ∧ (e 13) ∧ (e 22)) ∨ ((¬e 9) ∧ (¬e 13) ∧ (¬e 22)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))

theorem eightReject328 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 6) ∧ (e 24)) ∨ ((¬e 4) ∧ (¬e 6) ∧ (¬e 24))) ∧ (((e 11) ∧ (e 13) ∧ (e 27)) ∨ ((¬e 11) ∧ (¬e 13) ∧ (¬e 27)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))

theorem eightReject329 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 1) ∧ (e 4) ∧ (e 6) ∧ (e 10) ∧ (e 12) ∧ (e 24)) ∨ ((¬e 1) ∧ (¬e 4) ∧ (¬e 6) ∧ (¬e 10) ∧ (¬e 12) ∧ (¬e 24))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))

theorem eightReject332 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 2) ∧ (e 4) ∧ (e 6) ∧ (e 15) ∧ (e 17) ∧ (e 24)) ∨ ((¬e 2) ∧ (¬e 4) ∧ (¬e 6) ∧ (¬e 15) ∧ (¬e 17) ∧ (¬e 24))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))

theorem eightReject335 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 3) ∧ (e 4) ∧ (e 6) ∧ (e 19) ∧ (e 21) ∧ (e 24)) ∨ ((¬e 3) ∧ (¬e 4) ∧ (¬e 6) ∧ (¬e 19) ∧ (¬e 21) ∧ (¬e 24))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))))))))))))))))))))))))))))))))

theorem eightReject338 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 5) ∧ (e 6) ∧ (e 26)) ∨ ((¬e 5) ∧ (¬e 6) ∧ (¬e 26))) ∧ (((e 19) ∧ (e 22) ∧ (e 25)) ∨ ((¬e 19) ∧ (¬e 22) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))

theorem eightReject339 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 5) ∧ (e 6) ∧ (e 26)) ∨ ((¬e 5) ∧ (¬e 6) ∧ (¬e 26))) ∧ (((e 15) ∧ (e 18) ∧ (e 25)) ∨ ((¬e 15) ∧ (¬e 18) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))

theorem eightReject340 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 5) ∧ (e 6) ∧ (e 26)) ∨ ((¬e 5) ∧ (¬e 6) ∧ (¬e 26))) ∧ (((e 8) ∧ (e 9) ∧ (e 14)) ∨ ((¬e 8) ∧ (¬e 9) ∧ (¬e 14)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))

theorem eightReject341 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 5) ∧ (e 6) ∧ (e 26)) ∨ ((¬e 5) ∧ (¬e 6) ∧ (¬e 26))) ∧ (((e 14) ∧ (e 18) ∧ (e 22)) ∨ ((¬e 14) ∧ (¬e 18) ∧ (¬e 22)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))

theorem eightReject342 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 5) ∧ (e 6) ∧ (e 26)) ∨ ((¬e 5) ∧ (¬e 6) ∧ (¬e 26))) ∧ (((e 8) ∧ (e 10) ∧ (e 15)) ∨ ((¬e 8) ∧ (¬e 10) ∧ (¬e 15)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))

theorem eightReject343 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 5) ∧ (e 6) ∧ (e 26)) ∨ ((¬e 5) ∧ (¬e 6) ∧ (¬e 26))) ∧ (((e 9) ∧ (e 10) ∧ (e 19)) ∨ ((¬e 9) ∧ (¬e 10) ∧ (¬e 19)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))

theorem eightReject344 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 5) ∧ (e 6) ∧ (e 26)) ∨ ((¬e 5) ∧ (¬e 6) ∧ (¬e 26))) ∧ (((e 14) ∧ (e 15) ∧ (e 19)) ∨ ((¬e 14) ∧ (¬e 15) ∧ (¬e 19)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))

theorem eightReject345 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 5) ∧ (e 6) ∧ (e 26)) ∨ ((¬e 5) ∧ (¬e 6) ∧ (¬e 26))) ∧ (((e 8) ∧ (e 13) ∧ (e 18)) ∨ ((¬e 8) ∧ (¬e 13) ∧ (¬e 18)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))

theorem eightReject346 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 5) ∧ (e 6) ∧ (e 26)) ∨ ((¬e 5) ∧ (¬e 6) ∧ (¬e 26))) ∧ (((e 9) ∧ (e 13) ∧ (e 22)) ∨ ((¬e 9) ∧ (¬e 13) ∧ (¬e 22)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))

theorem eightReject347 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 5) ∧ (e 6) ∧ (e 26)) ∨ ((¬e 5) ∧ (¬e 6) ∧ (¬e 26))) ∧ (((e 10) ∧ (e 13) ∧ (e 25)) ∨ ((¬e 10) ∧ (¬e 13) ∧ (¬e 25)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))

theorem eightReject348 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 1) ∧ (e 5) ∧ (e 6) ∧ (e 11) ∧ (e 12) ∧ (e 26)) ∨ ((¬e 1) ∧ (¬e 5) ∧ (¬e 6) ∧ (¬e 11) ∧ (¬e 12) ∧ (¬e 26))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))

theorem eightReject351 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 2) ∧ (e 5) ∧ (e 6) ∧ (e 16) ∧ (e 17) ∧ (e 26)) ∨ ((¬e 2) ∧ (¬e 5) ∧ (¬e 6) ∧ (¬e 16) ∧ (¬e 17) ∧ (¬e 26))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))))))))))))))))))))))))))))))))))

theorem eightReject354 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 3) ∧ (e 5) ∧ (e 6) ∧ (e 20) ∧ (e 21) ∧ (e 26)) ∨ ((¬e 3) ∧ (¬e 5) ∧ (¬e 6) ∧ (¬e 20) ∧ (¬e 21) ∧ (¬e 26))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))

theorem eightReject357 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 4) ∧ (e 5) ∧ (e 6) ∧ (e 23) ∧ (e 24) ∧ (e 26)) ∨ ((¬e 4) ∧ (¬e 5) ∧ (¬e 6) ∧ (¬e 23) ∧ (¬e 24) ∧ (¬e 26))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))

theorem eightReject362 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 8) ∧ (e 9) ∧ (e 14)) ∨ ((¬e 8) ∧ (¬e 9) ∧ (¬e 14))) ∧ (((e 23) ∧ (e 24) ∧ (e 26)) ∨ ((¬e 23) ∧ (¬e 24) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))

theorem eightReject364 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 8) ∧ (e 10) ∧ (e 15)) ∨ ((¬e 8) ∧ (¬e 10) ∧ (¬e 15))) ∧ (((e 20) ∧ (e 21) ∧ (e 26)) ∨ ((¬e 20) ∧ (¬e 21) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))))

theorem eightReject365 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 9) ∧ (e 10) ∧ (e 19)) ∨ ((¬e 9) ∧ (¬e 10) ∧ (¬e 19))) ∧ (((e 16) ∧ (e 17) ∧ (e 26)) ∨ ((¬e 16) ∧ (¬e 17) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))))

theorem eightReject368 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 8) ∧ (e 11) ∧ (e 16)) ∨ ((¬e 8) ∧ (¬e 11) ∧ (¬e 16))) ∧ (((e 19) ∧ (e 21) ∧ (e 24)) ∨ ((¬e 19) ∧ (¬e 21) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hp)))))))))))))))))))))))))

theorem eightReject369 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 9) ∧ (e 11) ∧ (e 20)) ∨ ((¬e 9) ∧ (¬e 11) ∧ (¬e 20))) ∧ (((e 15) ∧ (e 17) ∧ (e 24)) ∨ ((¬e 15) ∧ (¬e 17) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp))))))))))))))))))))))))))

theorem eightReject371 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 10) ∧ (e 11) ∧ (e 23)) ∨ ((¬e 10) ∧ (¬e 11) ∧ (¬e 23))) ∧ (((e 14) ∧ (e 17) ∧ (e 21)) ∨ ((¬e 14) ∧ (¬e 17) ∧ (¬e 21)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))

theorem eightReject375 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 8) ∧ (e 12) ∧ (e 17)) ∨ ((¬e 8) ∧ (¬e 12) ∧ (¬e 17))) ∧ (((e 19) ∧ (e 20) ∧ (e 23)) ∨ ((¬e 19) ∧ (¬e 20) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))

theorem eightReject376 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 9) ∧ (e 12) ∧ (e 21)) ∨ ((¬e 9) ∧ (¬e 12) ∧ (¬e 21))) ∧ (((e 15) ∧ (e 16) ∧ (e 23)) ∨ ((¬e 15) ∧ (¬e 16) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))

theorem eightReject378 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 10) ∧ (e 12) ∧ (e 24)) ∨ ((¬e 10) ∧ (¬e 12) ∧ (¬e 24))) ∧ (((e 14) ∧ (e 16) ∧ (e 20)) ∨ ((¬e 14) ∧ (¬e 16) ∧ (¬e 20)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))

theorem eightReject381 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 11) ∧ (e 12) ∧ (e 26)) ∨ ((¬e 11) ∧ (¬e 12) ∧ (¬e 26))) ∧ (((e 14) ∧ (e 15) ∧ (e 19)) ∨ ((¬e 14) ∧ (¬e 15) ∧ (¬e 19)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))))))

theorem eightReject385 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 7) ∧ (e 13)) ∨ ((¬e 1) ∧ (¬e 7) ∧ (¬e 13))) ∧ (((e 23) ∧ (e 24) ∧ (e 26)) ∨ ((¬e 23) ∧ (¬e 24) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp)))))))))))))))))))))))))))

theorem eightReject386 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 7) ∧ (e 13)) ∨ ((¬e 1) ∧ (¬e 7) ∧ (¬e 13))) ∧ (((e 20) ∧ (e 21) ∧ (e 26)) ∨ ((¬e 20) ∧ (¬e 21) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))

theorem eightReject387 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 7) ∧ (e 13)) ∨ ((¬e 1) ∧ (¬e 7) ∧ (¬e 13))) ∧ (((e 14) ∧ (e 15) ∧ (e 19)) ∨ ((¬e 14) ∧ (¬e 15) ∧ (¬e 19)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))

theorem eightReject388 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 7) ∧ (e 13)) ∨ ((¬e 1) ∧ (¬e 7) ∧ (¬e 13))) ∧ (((e 19) ∧ (e 21) ∧ (e 24)) ∨ ((¬e 19) ∧ (¬e 21) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))

theorem eightReject389 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 7) ∧ (e 13)) ∨ ((¬e 1) ∧ (¬e 7) ∧ (¬e 13))) ∧ (((e 14) ∧ (e 16) ∧ (e 20)) ∨ ((¬e 14) ∧ (¬e 16) ∧ (¬e 20)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))

theorem eightReject390 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 7) ∧ (e 13)) ∨ ((¬e 1) ∧ (¬e 7) ∧ (¬e 13))) ∧ (((e 15) ∧ (e 16) ∧ (e 23)) ∨ ((¬e 15) ∧ (¬e 16) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))

theorem eightReject391 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 7) ∧ (e 13)) ∨ ((¬e 1) ∧ (¬e 7) ∧ (¬e 13))) ∧ (((e 19) ∧ (e 20) ∧ (e 23)) ∨ ((¬e 19) ∧ (¬e 20) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))

theorem eightReject392 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 7) ∧ (e 13)) ∨ ((¬e 1) ∧ (¬e 7) ∧ (¬e 13))) ∧ (((e 14) ∧ (e 17) ∧ (e 21)) ∨ ((¬e 14) ∧ (¬e 17) ∧ (¬e 21)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))

theorem eightReject393 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 7) ∧ (e 13)) ∨ ((¬e 1) ∧ (¬e 7) ∧ (¬e 13))) ∧ (((e 15) ∧ (e 17) ∧ (e 24)) ∨ ((¬e 15) ∧ (¬e 17) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))

theorem eightReject394 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 1) ∧ (e 7) ∧ (e 13)) ∨ ((¬e 1) ∧ (¬e 7) ∧ (¬e 13))) ∧ (((e 16) ∧ (e 17) ∧ (e 26)) ∨ ((¬e 16) ∧ (¬e 17) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))))

theorem eightReject395 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 7) ∧ (e 18)) ∨ ((¬e 2) ∧ (¬e 7) ∧ (¬e 18))) ∧ (((e 23) ∧ (e 24) ∧ (e 26)) ∨ ((¬e 23) ∧ (¬e 24) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))))

theorem eightReject396 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 7) ∧ (e 18)) ∨ ((¬e 2) ∧ (¬e 7) ∧ (¬e 18))) ∧ (((e 20) ∧ (e 21) ∧ (e 26)) ∨ ((¬e 20) ∧ (¬e 21) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))))))

theorem eightReject397 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 7) ∧ (e 18)) ∨ ((¬e 2) ∧ (¬e 7) ∧ (¬e 18))) ∧ (((e 9) ∧ (e 10) ∧ (e 19)) ∨ ((¬e 9) ∧ (¬e 10) ∧ (¬e 19)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))))))

theorem eightReject398 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 7) ∧ (e 18)) ∨ ((¬e 2) ∧ (¬e 7) ∧ (¬e 18))) ∧ (((e 19) ∧ (e 21) ∧ (e 24)) ∨ ((¬e 19) ∧ (¬e 21) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))))))))

theorem eightReject399 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 7) ∧ (e 18)) ∨ ((¬e 2) ∧ (¬e 7) ∧ (¬e 18))) ∧ (((e 9) ∧ (e 11) ∧ (e 20)) ∨ ((¬e 9) ∧ (¬e 11) ∧ (¬e 20)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))))))))))))))))))))))))))))))))))))

theorem eightReject400 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 7) ∧ (e 18)) ∨ ((¬e 2) ∧ (¬e 7) ∧ (¬e 18))) ∧ (((e 10) ∧ (e 11) ∧ (e 23)) ∨ ((¬e 10) ∧ (¬e 11) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hp)))))))))))))))))))))))))))

theorem eightReject401 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 7) ∧ (e 18)) ∨ ((¬e 2) ∧ (¬e 7) ∧ (¬e 18))) ∧ (((e 19) ∧ (e 20) ∧ (e 23)) ∨ ((¬e 19) ∧ (¬e 20) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp))))))))))))))))))))))))))))

theorem eightReject402 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 7) ∧ (e 18)) ∨ ((¬e 2) ∧ (¬e 7) ∧ (¬e 18))) ∧ (((e 9) ∧ (e 12) ∧ (e 21)) ∨ ((¬e 9) ∧ (¬e 12) ∧ (¬e 21)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))

theorem eightReject403 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 7) ∧ (e 18)) ∨ ((¬e 2) ∧ (¬e 7) ∧ (¬e 18))) ∧ (((e 10) ∧ (e 12) ∧ (e 24)) ∨ ((¬e 10) ∧ (¬e 12) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))

theorem eightReject404 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 2) ∧ (e 7) ∧ (e 18)) ∨ ((¬e 2) ∧ (¬e 7) ∧ (¬e 18))) ∧ (((e 11) ∧ (e 12) ∧ (e 26)) ∨ ((¬e 11) ∧ (¬e 12) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))

theorem eightReject405 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 1) ∧ (e 2) ∧ (e 7) ∧ (e 8) ∧ (e 13) ∧ (e 18)) ∨ ((¬e 1) ∧ (¬e 2) ∧ (¬e 7) ∧ (¬e 8) ∧ (¬e 13) ∧ (¬e 18))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))

theorem eightReject408 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 7) ∧ (e 22)) ∨ ((¬e 3) ∧ (¬e 7) ∧ (¬e 22))) ∧ (((e 23) ∧ (e 24) ∧ (e 26)) ∨ ((¬e 23) ∧ (¬e 24) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))

theorem eightReject409 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 7) ∧ (e 22)) ∨ ((¬e 3) ∧ (¬e 7) ∧ (¬e 22))) ∧ (((e 16) ∧ (e 17) ∧ (e 26)) ∨ ((¬e 16) ∧ (¬e 17) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))))

theorem eightReject410 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 7) ∧ (e 22)) ∨ ((¬e 3) ∧ (¬e 7) ∧ (¬e 22))) ∧ (((e 8) ∧ (e 10) ∧ (e 15)) ∨ ((¬e 8) ∧ (¬e 10) ∧ (¬e 15)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))))

theorem eightReject411 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 7) ∧ (e 22)) ∨ ((¬e 3) ∧ (¬e 7) ∧ (¬e 22))) ∧ (((e 15) ∧ (e 17) ∧ (e 24)) ∨ ((¬e 15) ∧ (¬e 17) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))))))

theorem eightReject412 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 7) ∧ (e 22)) ∨ ((¬e 3) ∧ (¬e 7) ∧ (¬e 22))) ∧ (((e 8) ∧ (e 11) ∧ (e 16)) ∨ ((¬e 8) ∧ (¬e 11) ∧ (¬e 16)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))))))

theorem eightReject413 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 7) ∧ (e 22)) ∨ ((¬e 3) ∧ (¬e 7) ∧ (¬e 22))) ∧ (((e 10) ∧ (e 11) ∧ (e 23)) ∨ ((¬e 10) ∧ (¬e 11) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))))))))

theorem eightReject414 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 7) ∧ (e 22)) ∨ ((¬e 3) ∧ (¬e 7) ∧ (¬e 22))) ∧ (((e 15) ∧ (e 16) ∧ (e 23)) ∨ ((¬e 15) ∧ (¬e 16) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))))))))

theorem eightReject415 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 7) ∧ (e 22)) ∨ ((¬e 3) ∧ (¬e 7) ∧ (¬e 22))) ∧ (((e 8) ∧ (e 12) ∧ (e 17)) ∨ ((¬e 8) ∧ (¬e 12) ∧ (¬e 17)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))))))))))))))))))))))))))))))))))))))

theorem eightReject416 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 7) ∧ (e 22)) ∨ ((¬e 3) ∧ (¬e 7) ∧ (¬e 22))) ∧ (((e 10) ∧ (e 12) ∧ (e 24)) ∨ ((¬e 10) ∧ (¬e 12) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hp))))))))))))))))))))))))))))

theorem eightReject417 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 3) ∧ (e 7) ∧ (e 22)) ∨ ((¬e 3) ∧ (¬e 7) ∧ (¬e 22))) ∧ (((e 11) ∧ (e 12) ∧ (e 26)) ∨ ((¬e 11) ∧ (¬e 12) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp)))))))))))))))))))))))))))))

theorem eightReject418 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 1) ∧ (e 3) ∧ (e 7) ∧ (e 9) ∧ (e 13) ∧ (e 22)) ∨ ((¬e 1) ∧ (¬e 3) ∧ (¬e 7) ∧ (¬e 9) ∧ (¬e 13) ∧ (¬e 22))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))

theorem eightReject421 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 2) ∧ (e 3) ∧ (e 7) ∧ (e 14) ∧ (e 18) ∧ (e 22)) ∨ ((¬e 2) ∧ (¬e 3) ∧ (¬e 7) ∧ (¬e 14) ∧ (¬e 18) ∧ (¬e 22))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))

theorem eightReject424 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 7) ∧ (e 25)) ∨ ((¬e 4) ∧ (¬e 7) ∧ (¬e 25))) ∧ (((e 20) ∧ (e 21) ∧ (e 26)) ∨ ((¬e 20) ∧ (¬e 21) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))))

theorem eightReject425 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 7) ∧ (e 25)) ∨ ((¬e 4) ∧ (¬e 7) ∧ (¬e 25))) ∧ (((e 16) ∧ (e 17) ∧ (e 26)) ∨ ((¬e 16) ∧ (¬e 17) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))))

theorem eightReject426 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 7) ∧ (e 25)) ∨ ((¬e 4) ∧ (¬e 7) ∧ (¬e 25))) ∧ (((e 8) ∧ (e 9) ∧ (e 14)) ∨ ((¬e 8) ∧ (¬e 9) ∧ (¬e 14)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))))))

theorem eightReject427 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 7) ∧ (e 25)) ∨ ((¬e 4) ∧ (¬e 7) ∧ (¬e 25))) ∧ (((e 14) ∧ (e 17) ∧ (e 21)) ∨ ((¬e 14) ∧ (¬e 17) ∧ (¬e 21)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))))))

theorem eightReject428 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 7) ∧ (e 25)) ∨ ((¬e 4) ∧ (¬e 7) ∧ (¬e 25))) ∧ (((e 8) ∧ (e 11) ∧ (e 16)) ∨ ((¬e 8) ∧ (¬e 11) ∧ (¬e 16)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))))))))

theorem eightReject429 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 7) ∧ (e 25)) ∨ ((¬e 4) ∧ (¬e 7) ∧ (¬e 25))) ∧ (((e 9) ∧ (e 11) ∧ (e 20)) ∨ ((¬e 9) ∧ (¬e 11) ∧ (¬e 20)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))))))))

theorem eightReject430 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 7) ∧ (e 25)) ∨ ((¬e 4) ∧ (¬e 7) ∧ (¬e 25))) ∧ (((e 14) ∧ (e 16) ∧ (e 20)) ∨ ((¬e 14) ∧ (¬e 16) ∧ (¬e 20)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))))))))))

theorem eightReject431 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 7) ∧ (e 25)) ∨ ((¬e 4) ∧ (¬e 7) ∧ (¬e 25))) ∧ (((e 8) ∧ (e 12) ∧ (e 17)) ∨ ((¬e 8) ∧ (¬e 12) ∧ (¬e 17)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))))))))))))))))))))))))))))))))))))))

theorem eightReject432 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 7) ∧ (e 25)) ∨ ((¬e 4) ∧ (¬e 7) ∧ (¬e 25))) ∧ (((e 9) ∧ (e 12) ∧ (e 21)) ∨ ((¬e 9) ∧ (¬e 12) ∧ (¬e 21)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hp)))))))))))))))))))))))))))))

theorem eightReject433 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 4) ∧ (e 7) ∧ (e 25)) ∨ ((¬e 4) ∧ (¬e 7) ∧ (¬e 25))) ∧ (((e 11) ∧ (e 12) ∧ (e 26)) ∨ ((¬e 11) ∧ (¬e 12) ∧ (¬e 26)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp))))))))))))))))))))))))))))))

theorem eightReject434 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 1) ∧ (e 4) ∧ (e 7) ∧ (e 10) ∧ (e 13) ∧ (e 25)) ∨ ((¬e 1) ∧ (¬e 4) ∧ (¬e 7) ∧ (¬e 10) ∧ (¬e 13) ∧ (¬e 25))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))

theorem eightReject437 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 2) ∧ (e 4) ∧ (e 7) ∧ (e 15) ∧ (e 18) ∧ (e 25)) ∨ ((¬e 2) ∧ (¬e 4) ∧ (¬e 7) ∧ (¬e 15) ∧ (¬e 18) ∧ (¬e 25))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))

theorem eightReject440 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 3) ∧ (e 4) ∧ (e 7) ∧ (e 19) ∧ (e 22) ∧ (e 25)) ∨ ((¬e 3) ∧ (¬e 4) ∧ (¬e 7) ∧ (¬e 19) ∧ (¬e 22) ∧ (¬e 25))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))))

theorem eightReject443 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 5) ∧ (e 7) ∧ (e 27)) ∨ ((¬e 5) ∧ (¬e 7) ∧ (¬e 27))) ∧ (((e 19) ∧ (e 21) ∧ (e 24)) ∨ ((¬e 19) ∧ (¬e 21) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))))))))

theorem eightReject444 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 5) ∧ (e 7) ∧ (e 27)) ∨ ((¬e 5) ∧ (¬e 7) ∧ (¬e 27))) ∧ (((e 15) ∧ (e 17) ∧ (e 24)) ∨ ((¬e 15) ∧ (¬e 17) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))))))))

theorem eightReject445 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 5) ∧ (e 7) ∧ (e 27)) ∨ ((¬e 5) ∧ (¬e 7) ∧ (¬e 27))) ∧ (((e 8) ∧ (e 9) ∧ (e 14)) ∨ ((¬e 8) ∧ (¬e 9) ∧ (¬e 14)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))))))))))

theorem eightReject446 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 5) ∧ (e 7) ∧ (e 27)) ∨ ((¬e 5) ∧ (¬e 7) ∧ (¬e 27))) ∧ (((e 14) ∧ (e 17) ∧ (e 21)) ∨ ((¬e 14) ∧ (¬e 17) ∧ (¬e 21)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))))))))))

theorem eightReject447 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 5) ∧ (e 7) ∧ (e 27)) ∨ ((¬e 5) ∧ (¬e 7) ∧ (¬e 27))) ∧ (((e 8) ∧ (e 10) ∧ (e 15)) ∨ ((¬e 8) ∧ (¬e 10) ∧ (¬e 15)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))))))))))))))))))))))))))))))))))))))))

theorem eightReject448 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 5) ∧ (e 7) ∧ (e 27)) ∨ ((¬e 5) ∧ (¬e 7) ∧ (¬e 27))) ∧ (((e 9) ∧ (e 10) ∧ (e 19)) ∨ ((¬e 9) ∧ (¬e 10) ∧ (¬e 19)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hp))))))))))))))))))))))))))))))

theorem eightReject449 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 5) ∧ (e 7) ∧ (e 27)) ∨ ((¬e 5) ∧ (¬e 7) ∧ (¬e 27))) ∧ (((e 14) ∧ (e 15) ∧ (e 19)) ∨ ((¬e 14) ∧ (¬e 15) ∧ (¬e 19)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))

theorem eightReject450 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 5) ∧ (e 7) ∧ (e 27)) ∨ ((¬e 5) ∧ (¬e 7) ∧ (¬e 27))) ∧ (((e 8) ∧ (e 12) ∧ (e 17)) ∨ ((¬e 8) ∧ (¬e 12) ∧ (¬e 17)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))

theorem eightReject451 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 5) ∧ (e 7) ∧ (e 27)) ∨ ((¬e 5) ∧ (¬e 7) ∧ (¬e 27))) ∧ (((e 9) ∧ (e 12) ∧ (e 21)) ∨ ((¬e 9) ∧ (¬e 12) ∧ (¬e 21)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))

theorem eightReject452 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 5) ∧ (e 7) ∧ (e 27)) ∨ ((¬e 5) ∧ (¬e 7) ∧ (¬e 27))) ∧ (((e 10) ∧ (e 12) ∧ (e 24)) ∨ ((¬e 10) ∧ (¬e 12) ∧ (¬e 24)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))

theorem eightReject453 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 1) ∧ (e 5) ∧ (e 7) ∧ (e 11) ∧ (e 13) ∧ (e 27)) ∨ ((¬e 1) ∧ (¬e 5) ∧ (¬e 7) ∧ (¬e 11) ∧ (¬e 13) ∧ (¬e 27))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))

theorem eightReject456 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 2) ∧ (e 5) ∧ (e 7) ∧ (e 16) ∧ (e 18) ∧ (e 27)) ∨ ((¬e 2) ∧ (¬e 5) ∧ (¬e 7) ∧ (¬e 16) ∧ (¬e 18) ∧ (¬e 27))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))))))

theorem eightReject459 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 3) ∧ (e 5) ∧ (e 7) ∧ (e 20) ∧ (e 22) ∧ (e 27)) ∨ ((¬e 3) ∧ (¬e 5) ∧ (¬e 7) ∧ (¬e 20) ∧ (¬e 22) ∧ (¬e 27))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))))))))

theorem eightReject462 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 4) ∧ (e 5) ∧ (e 7) ∧ (e 23) ∧ (e 25) ∧ (e 27)) ∨ ((¬e 4) ∧ (¬e 5) ∧ (¬e 7) ∧ (¬e 23) ∧ (¬e 25) ∧ (¬e 27))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))))))))))))

theorem eightReject465 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 6) ∧ (e 7) ∧ (e 28)) ∨ ((¬e 6) ∧ (¬e 7) ∧ (¬e 28))) ∧ (((e 19) ∧ (e 20) ∧ (e 23)) ∨ ((¬e 19) ∧ (¬e 20) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))

theorem eightReject466 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 6) ∧ (e 7) ∧ (e 28)) ∨ ((¬e 6) ∧ (¬e 7) ∧ (¬e 28))) ∧ (((e 15) ∧ (e 16) ∧ (e 23)) ∨ ((¬e 15) ∧ (¬e 16) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))

theorem eightReject467 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 6) ∧ (e 7) ∧ (e 28)) ∨ ((¬e 6) ∧ (¬e 7) ∧ (¬e 28))) ∧ (((e 8) ∧ (e 9) ∧ (e 14)) ∨ ((¬e 8) ∧ (¬e 9) ∧ (¬e 14)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))

theorem eightReject468 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 6) ∧ (e 7) ∧ (e 28)) ∨ ((¬e 6) ∧ (¬e 7) ∧ (¬e 28))) ∧ (((e 14) ∧ (e 16) ∧ (e 20)) ∨ ((¬e 14) ∧ (¬e 16) ∧ (¬e 20)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))

theorem eightReject469 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 6) ∧ (e 7) ∧ (e 28)) ∨ ((¬e 6) ∧ (¬e 7) ∧ (¬e 28))) ∧ (((e 8) ∧ (e 10) ∧ (e 15)) ∨ ((¬e 8) ∧ (¬e 10) ∧ (¬e 15)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))))

theorem eightReject470 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 6) ∧ (e 7) ∧ (e 28)) ∨ ((¬e 6) ∧ (¬e 7) ∧ (¬e 28))) ∧ (((e 9) ∧ (e 10) ∧ (e 19)) ∨ ((¬e 9) ∧ (¬e 10) ∧ (¬e 19)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))))

theorem eightReject471 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 6) ∧ (e 7) ∧ (e 28)) ∨ ((¬e 6) ∧ (¬e 7) ∧ (¬e 28))) ∧ (((e 14) ∧ (e 15) ∧ (e 19)) ∨ ((¬e 14) ∧ (¬e 15) ∧ (¬e 19)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))))))

theorem eightReject472 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 6) ∧ (e 7) ∧ (e 28)) ∨ ((¬e 6) ∧ (¬e 7) ∧ (¬e 28))) ∧ (((e 8) ∧ (e 11) ∧ (e 16)) ∨ ((¬e 8) ∧ (¬e 11) ∧ (¬e 16)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))))))

theorem eightReject473 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 6) ∧ (e 7) ∧ (e 28)) ∨ ((¬e 6) ∧ (¬e 7) ∧ (¬e 28))) ∧ (((e 9) ∧ (e 11) ∧ (e 20)) ∨ ((¬e 9) ∧ (¬e 11) ∧ (¬e 20)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))))))))

theorem eightReject474 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬((((e 6) ∧ (e 7) ∧ (e 28)) ∨ ((¬e 6) ∧ (¬e 7) ∧ (¬e 28))) ∧ (((e 10) ∧ (e 11) ∧ (e 23)) ∨ ((¬e 10) ∧ (¬e 11) ∧ (¬e 23)))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))))))))

theorem eightReject475 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 1) ∧ (e 6) ∧ (e 7) ∧ (e 12) ∧ (e 13) ∧ (e 28)) ∨ ((¬e 1) ∧ (¬e 6) ∧ (¬e 7) ∧ (¬e 12) ∧ (¬e 13) ∧ (¬e 28))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))))))))))

theorem eightReject478 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 2) ∧ (e 6) ∧ (e 7) ∧ (e 17) ∧ (e 18) ∧ (e 28)) ∨ ((¬e 2) ∧ (¬e 6) ∧ (¬e 7) ∧ (¬e 17) ∧ (¬e 18) ∧ (¬e 28))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))))))))))))

theorem eightReject481 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 3) ∧ (e 6) ∧ (e 7) ∧ (e 21) ∧ (e 22) ∧ (e 28)) ∨ ((¬e 3) ∧ (¬e 6) ∧ (¬e 7) ∧ (¬e 21) ∧ (¬e 22) ∧ (¬e 28))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))

theorem eightReject484 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 4) ∧ (e 6) ∧ (e 7) ∧ (e 24) ∧ (e 25) ∧ (e 28)) ∨ ((¬e 4) ∧ (¬e 6) ∧ (¬e 7) ∧ (¬e 24) ∧ (¬e 25) ∧ (¬e 28))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))))))))))))))))

theorem eightReject487 (e : Nat → Prop) (hnot : ¬eightPropSearch e) :
    ¬(((e 5) ∧ (e 6) ∧ (e 7) ∧ (e 26) ∧ (e 27) ∧ (e 28)) ∨ ((¬e 5) ∧ (¬e 6) ∧ (¬e 7) ∧ (¬e 26) ∧ (¬e 27) ∧ (¬e 28))) :=
  fun hp => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))))))))))))))))))))

end A403114
