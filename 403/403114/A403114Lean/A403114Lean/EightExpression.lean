import A403114Lean.EightCandidates

namespace A403114

-- Large generated syntax needs no style linting; kernel checking is unchanged.
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def expandedEightBlock0 (g : BitVec 28) : Bool :=
  let h3 : Bool := ((g.getLsbD 0 && true) || ((!g.getLsbD 0) && true));
  let h12 : Bool := ((g.getLsbD 13 && true) || ((!g.getLsbD 13) && true));
  let h20 : Bool := ((g.getLsbD 14 && true) || ((!g.getLsbD 14) && true));
  let h28 : Bool := ((g.getLsbD 13 && (g.getLsbD 14 && (g.getLsbD 18 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 14) && ((!g.getLsbD 18) && true))));
  let h36 : Bool := ((g.getLsbD 15 && true) || ((!g.getLsbD 15) && true));
  let h44 : Bool := ((g.getLsbD 13 && (g.getLsbD 15 && (g.getLsbD 19 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 15) && ((!g.getLsbD 19) && true))));
  let h52 : Bool := ((g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 22 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 22) && true))));
  let h60 : Bool := ((g.getLsbD 13 && (g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 22 && true)))))) || ((!g.getLsbD 13) && ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 22) && true)))))));
  let h68 : Bool := ((g.getLsbD 16 && true) || ((!g.getLsbD 16) && true));
  let h76 : Bool := ((g.getLsbD 13 && (g.getLsbD 16 && (g.getLsbD 20 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 16) && ((!g.getLsbD 20) && true))));
  let h84 : Bool := ((g.getLsbD 14 && (g.getLsbD 16 && (g.getLsbD 23 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 16) && ((!g.getLsbD 23) && true))));
  let h92 : Bool := ((g.getLsbD 13 && (g.getLsbD 14 && (g.getLsbD 16 && (g.getLsbD 18 && (g.getLsbD 20 && (g.getLsbD 23 && true)))))) || ((!g.getLsbD 13) && ((!g.getLsbD 14) && ((!g.getLsbD 16) && ((!g.getLsbD 18) && ((!g.getLsbD 20) && ((!g.getLsbD 23) && true)))))));
  let h100 : Bool := ((g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 25 && true))) || ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 25) && true))));
  let h108 : Bool := ((g.getLsbD 13 && (g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 13) && ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 25) && true)))))));
  let h112 : Bool := ((g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 25 && true))) || ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 25) && true))));
  let h116 : Bool := ((g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 25) && true)))))));
  let h120 : Bool := ((g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 25) && true)))))));
  let h132 : Bool := ((g.getLsbD 17 && true) || ((!g.getLsbD 17) && true));
  let h136 : Bool := ((g.getLsbD 21 && true) || ((!g.getLsbD 21) && true));
  let h140 : Bool := ((g.getLsbD 13 && (g.getLsbD 17 && (g.getLsbD 21 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 17) && ((!g.getLsbD 21) && true))));
  let h144 : Bool := ((g.getLsbD 24 && true) || ((!g.getLsbD 24) && true));
  let h152 : Bool := ((g.getLsbD 18 && (g.getLsbD 21 && (g.getLsbD 24 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 21) && ((!g.getLsbD 24) && true))));
  let h160 : Bool := ((g.getLsbD 26 && true) || ((!g.getLsbD 26) && true));
  let h168 : Bool := ((g.getLsbD 19 && (g.getLsbD 21 && (g.getLsbD 26 && true))) || ((!g.getLsbD 19) && ((!g.getLsbD 21) && ((!g.getLsbD 26) && true))));
  let h176 : Bool := ((g.getLsbD 22 && (g.getLsbD 24 && (g.getLsbD 26 && true))) || ((!g.getLsbD 22) && ((!g.getLsbD 24) && ((!g.getLsbD 26) && true))));
  let h184 : Bool := ((g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 21 && (g.getLsbD 22 && (g.getLsbD 24 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 21) && ((!g.getLsbD 22) && ((!g.getLsbD 24) && ((!g.getLsbD 26) && true)))))));
  let h192 : Bool := ((g.getLsbD 27 && true) || ((!g.getLsbD 27) && true));
  let h200 : Bool := ((g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 27 && true))) || ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 27) && true))));
  let h208 : Bool := ((g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 27 && true))) || ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 27) && true))));
  let h216 : Bool := ((g.getLsbD 18 && (g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 18) && ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 27) && true)))))));
  let h224 : Bool := ((g.getLsbD 25 && (g.getLsbD 26 && (g.getLsbD 27 && true))) || ((!g.getLsbD 25) && ((!g.getLsbD 26) && ((!g.getLsbD 27) && true))));
  let h232 : Bool := ((g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 25 && (g.getLsbD 26 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 25) && ((!g.getLsbD 26) && ((!g.getLsbD 27) && true)))))));
  let h240 : Bool := ((g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 25 && (g.getLsbD 26 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 25) && ((!g.getLsbD 26) && ((!g.getLsbD 27) && true)))))));
  (((h3 && h12) && h240) || (((h3 && h20) && h232) || (((h3 && h28) && h224) || (((h3 && h36) && h216) || (((h3 && h44) && h208) || (((h3 && h52) && h200) || (((h3 && h60) && h192) || (((h3 && h68) && h184) || (((h3 && h76) && h176) || (((h3 && h84) && h168) || (((h3 && h92) && h160) || (((h3 && h100) && h152) || (((h3 && h108) && h144) || (((h3 && h116) && h136) || (((h3 && h132) && h120) || (((h3 && h140) && h112) || false))))))))))))))))

theorem eightBlock0_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock0.any (testCover8 g)=expandedEightBlock0 g := by
  rfl

def expandedEightBlock1 (g : BitVec 28) : Bool :=
  let h3 : Bool := ((g.getLsbD 0 && true) || ((!g.getLsbD 0) && true));
  let h5 : Bool := ((g.getLsbD 1 && true) || ((!g.getLsbD 1) && true));
  let h10 : Bool := ((g.getLsbD 8 && true) || ((!g.getLsbD 8) && true));
  let h18 : Bool := ((g.getLsbD 9 && true) || ((!g.getLsbD 9) && true));
  let h24 : Bool := ((g.getLsbD 18 && true) || ((!g.getLsbD 18) && true));
  let h26 : Bool := ((g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 18 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 18) && true))));
  let h34 : Bool := ((g.getLsbD 10 && true) || ((!g.getLsbD 10) && true));
  let h40 : Bool := ((g.getLsbD 19 && true) || ((!g.getLsbD 19) && true));
  let h42 : Bool := ((g.getLsbD 8 && (g.getLsbD 10 && (g.getLsbD 19 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 10) && ((!g.getLsbD 19) && true))));
  let h48 : Bool := ((g.getLsbD 22 && true) || ((!g.getLsbD 22) && true));
  let h50 : Bool := ((g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 22 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 22) && true))));
  let h56 : Bool := ((g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 22 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 22) && true))));
  let h58 : Bool := ((g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 22 && true)))))) || ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 22) && true)))))));
  let h72 : Bool := ((g.getLsbD 20 && true) || ((!g.getLsbD 20) && true));
  let h80 : Bool := ((g.getLsbD 23 && true) || ((!g.getLsbD 23) && true));
  let h88 : Bool := ((g.getLsbD 18 && (g.getLsbD 20 && (g.getLsbD 23 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 20) && ((!g.getLsbD 23) && true))));
  let h96 : Bool := ((g.getLsbD 25 && true) || ((!g.getLsbD 25) && true));
  let h104 : Bool := ((g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 25 && true))) || ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 25) && true))));
  let h148 : Bool := ((g.getLsbD 14 && (g.getLsbD 17 && (g.getLsbD 24 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 17) && ((!g.getLsbD 24) && true))));
  let h156 : Bool := ((g.getLsbD 13 && (g.getLsbD 14 && (g.getLsbD 17 && (g.getLsbD 18 && (g.getLsbD 21 && (g.getLsbD 24 && true)))))) || ((!g.getLsbD 13) && ((!g.getLsbD 14) && ((!g.getLsbD 17) && ((!g.getLsbD 18) && ((!g.getLsbD 21) && ((!g.getLsbD 24) && true)))))));
  let h164 : Bool := ((g.getLsbD 15 && (g.getLsbD 17 && (g.getLsbD 26 && true))) || ((!g.getLsbD 15) && ((!g.getLsbD 17) && ((!g.getLsbD 26) && true))));
  let h172 : Bool := ((g.getLsbD 13 && (g.getLsbD 15 && (g.getLsbD 17 && (g.getLsbD 19 && (g.getLsbD 21 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 13) && ((!g.getLsbD 15) && ((!g.getLsbD 17) && ((!g.getLsbD 19) && ((!g.getLsbD 21) && ((!g.getLsbD 26) && true)))))));
  let h180 : Bool := ((g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 17 && (g.getLsbD 22 && (g.getLsbD 24 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 17) && ((!g.getLsbD 22) && ((!g.getLsbD 24) && ((!g.getLsbD 26) && true)))))));
  let h192 : Bool := ((g.getLsbD 27 && true) || ((!g.getLsbD 27) && true));
  let h196 : Bool := ((g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 27 && true))) || ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 27) && true))));
  let h200 : Bool := ((g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 27 && true))) || ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 27) && true))));
  let h204 : Bool := ((g.getLsbD 13 && (g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 13) && ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 27) && true)))))));
  let h208 : Bool := ((g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 27 && true))) || ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 27) && true))));
  let h212 : Bool := ((g.getLsbD 14 && (g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 14) && ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 27) && true)))))));
  let h216 : Bool := ((g.getLsbD 18 && (g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 18) && ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 27) && true)))))));
  let h224 : Bool := ((g.getLsbD 25 && (g.getLsbD 26 && (g.getLsbD 27 && true))) || ((!g.getLsbD 25) && ((!g.getLsbD 26) && ((!g.getLsbD 27) && true))));
  let h228 : Bool := ((g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 25 && (g.getLsbD 26 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 25) && ((!g.getLsbD 26) && ((!g.getLsbD 27) && true)))))));
  let h232 : Bool := ((g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 25 && (g.getLsbD 26 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 25) && ((!g.getLsbD 26) && ((!g.getLsbD 27) && true)))))));
  let h240 : Bool := ((g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 25 && (g.getLsbD 26 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 25) && ((!g.getLsbD 26) && ((!g.getLsbD 27) && true)))))));
  (((h3 && h148) && h104) || (((h3 && h156) && h96) || (((h3 && h164) && h88) || (((h3 && h172) && h80) || (((h3 && h180) && h72) || (((h3 && h196) && h56) || (((h3 && h204) && h48) || (((h3 && h212) && h40) || (((h3 && h228) && h24) || (((h5 && h10) && h240) || (((h5 && h18) && h232) || (((h5 && h26) && h224) || (((h5 && h34) && h216) || (((h5 && h42) && h208) || (((h5 && h50) && h200) || (((h5 && h58) && h192) || false))))))))))))))))

theorem eightBlock1_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock1.any (testCover8 g)=expandedEightBlock1 g := by
  rfl

def expandedEightBlock2 (g : BitVec 28) : Bool :=
  let h5 : Bool := ((g.getLsbD 1 && true) || ((!g.getLsbD 1) && true));
  let h48 : Bool := ((g.getLsbD 22 && true) || ((!g.getLsbD 22) && true));
  let h56 : Bool := ((g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 22 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 22) && true))));
  let h66 : Bool := ((g.getLsbD 11 && true) || ((!g.getLsbD 11) && true));
  let h72 : Bool := ((g.getLsbD 20 && true) || ((!g.getLsbD 20) && true));
  let h74 : Bool := ((g.getLsbD 8 && (g.getLsbD 11 && (g.getLsbD 20 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 11) && ((!g.getLsbD 20) && true))));
  let h80 : Bool := ((g.getLsbD 23 && true) || ((!g.getLsbD 23) && true));
  let h82 : Bool := ((g.getLsbD 9 && (g.getLsbD 11 && (g.getLsbD 23 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 11) && ((!g.getLsbD 23) && true))));
  let h88 : Bool := ((g.getLsbD 18 && (g.getLsbD 20 && (g.getLsbD 23 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 20) && ((!g.getLsbD 23) && true))));
  let h90 : Bool := ((g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 11 && (g.getLsbD 18 && (g.getLsbD 20 && (g.getLsbD 23 && true)))))) || ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 11) && ((!g.getLsbD 18) && ((!g.getLsbD 20) && ((!g.getLsbD 23) && true)))))));
  let h96 : Bool := ((g.getLsbD 25 && true) || ((!g.getLsbD 25) && true));
  let h98 : Bool := ((g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 25 && true))) || ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 25) && true))));
  let h104 : Bool := ((g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 25 && true))) || ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 25) && true))));
  let h106 : Bool := ((g.getLsbD 8 && (g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 8) && ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 25) && true)))))));
  let h112 : Bool := ((g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 25 && true))) || ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 25) && true))));
  let h114 : Bool := ((g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 25) && true)))))));
  let h120 : Bool := ((g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 25) && true)))))));
  let h130 : Bool := ((g.getLsbD 12 && true) || ((!g.getLsbD 12) && true));
  let h136 : Bool := ((g.getLsbD 21 && true) || ((!g.getLsbD 21) && true));
  let h138 : Bool := ((g.getLsbD 8 && (g.getLsbD 12 && (g.getLsbD 21 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 12) && ((!g.getLsbD 21) && true))));
  let h144 : Bool := ((g.getLsbD 24 && true) || ((!g.getLsbD 24) && true));
  let h146 : Bool := ((g.getLsbD 9 && (g.getLsbD 12 && (g.getLsbD 24 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 12) && ((!g.getLsbD 24) && true))));
  let h152 : Bool := ((g.getLsbD 18 && (g.getLsbD 21 && (g.getLsbD 24 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 21) && ((!g.getLsbD 24) && true))));
  let h154 : Bool := ((g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 12 && (g.getLsbD 18 && (g.getLsbD 21 && (g.getLsbD 24 && true)))))) || ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 12) && ((!g.getLsbD 18) && ((!g.getLsbD 21) && ((!g.getLsbD 24) && true)))))));
  let h160 : Bool := ((g.getLsbD 26 && true) || ((!g.getLsbD 26) && true));
  let h162 : Bool := ((g.getLsbD 10 && (g.getLsbD 12 && (g.getLsbD 26 && true))) || ((!g.getLsbD 10) && ((!g.getLsbD 12) && ((!g.getLsbD 26) && true))));
  let h168 : Bool := ((g.getLsbD 19 && (g.getLsbD 21 && (g.getLsbD 26 && true))) || ((!g.getLsbD 19) && ((!g.getLsbD 21) && ((!g.getLsbD 26) && true))));
  let h170 : Bool := ((g.getLsbD 8 && (g.getLsbD 10 && (g.getLsbD 12 && (g.getLsbD 19 && (g.getLsbD 21 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 8) && ((!g.getLsbD 10) && ((!g.getLsbD 12) && ((!g.getLsbD 19) && ((!g.getLsbD 21) && ((!g.getLsbD 26) && true)))))));
  let h176 : Bool := ((g.getLsbD 22 && (g.getLsbD 24 && (g.getLsbD 26 && true))) || ((!g.getLsbD 22) && ((!g.getLsbD 24) && ((!g.getLsbD 26) && true))));
  let h178 : Bool := ((g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 12 && (g.getLsbD 22 && (g.getLsbD 24 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 12) && ((!g.getLsbD 22) && ((!g.getLsbD 24) && ((!g.getLsbD 26) && true)))))));
  let h184 : Bool := ((g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 21 && (g.getLsbD 22 && (g.getLsbD 24 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 21) && ((!g.getLsbD 22) && ((!g.getLsbD 24) && ((!g.getLsbD 26) && true)))))));
  let h194 : Bool := ((g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 27 && true))) || ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 27) && true))));
  let h202 : Bool := ((g.getLsbD 8 && (g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 8) && ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 27) && true)))))));
  (((h5 && h66) && h184) || (((h5 && h74) && h176) || (((h5 && h82) && h168) || (((h5 && h90) && h160) || (((h5 && h98) && h152) || (((h5 && h106) && h144) || (((h5 && h114) && h136) || (((h5 && h130) && h120) || (((h5 && h138) && h112) || (((h5 && h146) && h104) || (((h5 && h154) && h96) || (((h5 && h162) && h88) || (((h5 && h170) && h80) || (((h5 && h178) && h72) || (((h5 && h194) && h56) || (((h5 && h202) && h48) || false))))))))))))))))

theorem eightBlock2_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock2.any (testCover8 g)=expandedEightBlock2 g := by
  rfl

def expandedEightBlock3 (g : BitVec 28) : Bool :=
  let h5 : Bool := ((g.getLsbD 1 && true) || ((!g.getLsbD 1) && true));
  let h6 : Bool := ((g.getLsbD 7 && true) || ((!g.getLsbD 7) && true));
  let h7 : Bool := ((g.getLsbD 0 && (g.getLsbD 1 && (g.getLsbD 7 && true))) || ((!g.getLsbD 0) && ((!g.getLsbD 1) && ((!g.getLsbD 7) && true))));
  let h9 : Bool := ((g.getLsbD 2 && true) || ((!g.getLsbD 2) && true));
  let h18 : Bool := ((g.getLsbD 9 && true) || ((!g.getLsbD 9) && true));
  let h22 : Bool := ((g.getLsbD 7 && (g.getLsbD 9 && (g.getLsbD 14 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 9) && ((!g.getLsbD 14) && true))));
  let h24 : Bool := ((g.getLsbD 18 && true) || ((!g.getLsbD 18) && true));
  let h34 : Bool := ((g.getLsbD 10 && true) || ((!g.getLsbD 10) && true));
  let h40 : Bool := ((g.getLsbD 19 && true) || ((!g.getLsbD 19) && true));
  let h48 : Bool := ((g.getLsbD 22 && true) || ((!g.getLsbD 22) && true));
  let h56 : Bool := ((g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 22 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 22) && true))));
  let h72 : Bool := ((g.getLsbD 20 && true) || ((!g.getLsbD 20) && true));
  let h80 : Bool := ((g.getLsbD 23 && true) || ((!g.getLsbD 23) && true));
  let h88 : Bool := ((g.getLsbD 18 && (g.getLsbD 20 && (g.getLsbD 23 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 20) && ((!g.getLsbD 23) && true))));
  let h96 : Bool := ((g.getLsbD 25 && true) || ((!g.getLsbD 25) && true));
  let h104 : Bool := ((g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 25 && true))) || ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 25) && true))));
  let h112 : Bool := ((g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 25 && true))) || ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 25) && true))));
  let h136 : Bool := ((g.getLsbD 21 && true) || ((!g.getLsbD 21) && true));
  let h144 : Bool := ((g.getLsbD 24 && true) || ((!g.getLsbD 24) && true));
  let h152 : Bool := ((g.getLsbD 18 && (g.getLsbD 21 && (g.getLsbD 24 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 21) && ((!g.getLsbD 24) && true))));
  let h160 : Bool := ((g.getLsbD 26 && true) || ((!g.getLsbD 26) && true));
  let h168 : Bool := ((g.getLsbD 19 && (g.getLsbD 21 && (g.getLsbD 26 && true))) || ((!g.getLsbD 19) && ((!g.getLsbD 21) && ((!g.getLsbD 26) && true))));
  let h176 : Bool := ((g.getLsbD 22 && (g.getLsbD 24 && (g.getLsbD 26 && true))) || ((!g.getLsbD 22) && ((!g.getLsbD 24) && ((!g.getLsbD 26) && true))));
  let h192 : Bool := ((g.getLsbD 27 && true) || ((!g.getLsbD 27) && true));
  let h200 : Bool := ((g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 27 && true))) || ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 27) && true))));
  let h208 : Bool := ((g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 27 && true))) || ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 27) && true))));
  let h210 : Bool := ((g.getLsbD 9 && (g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 9) && ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 27) && true)))))));
  let h212 : Bool := ((g.getLsbD 14 && (g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 14) && ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 27) && true)))))));
  let h224 : Bool := ((g.getLsbD 25 && (g.getLsbD 26 && (g.getLsbD 27 && true))) || ((!g.getLsbD 25) && ((!g.getLsbD 26) && ((!g.getLsbD 27) && true))));
  let h226 : Bool := ((g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 25 && (g.getLsbD 26 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 25) && ((!g.getLsbD 26) && ((!g.getLsbD 27) && true)))))));
  let h228 : Bool := ((g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 25 && (g.getLsbD 26 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 25) && ((!g.getLsbD 26) && ((!g.getLsbD 27) && true)))))));
  let h240 : Bool := ((g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 25 && (g.getLsbD 26 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 25) && ((!g.getLsbD 26) && ((!g.getLsbD 27) && true)))))));
  (((h5 && h210) && h40) || (((h5 && h226) && h24) || (((h7 && h24) && h224) || (((h7 && h40) && h208) || (((h7 && h56) && h192) || (((h7 && h72) && h176) || (((h7 && h88) && h160) || (((h7 && h104) && h144) || (((h7 && h136) && h112) || (((h7 && h152) && h96) || (((h7 && h168) && h80) || (((h7 && h200) && h48) || (((h9 && h6) && h240) || (((h9 && h18) && h228) || (((h9 && h22) && h224) || (((h9 && h34) && h212) || false))))))))))))))))

theorem eightBlock3_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock3.any (testCover8 g)=expandedEightBlock3 g := by
  rfl

def expandedEightBlock4 (g : BitVec 28) : Bool :=
  let h9 : Bool := ((g.getLsbD 2 && true) || ((!g.getLsbD 2) && true));
  let h38 : Bool := ((g.getLsbD 7 && (g.getLsbD 10 && (g.getLsbD 15 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 10) && ((!g.getLsbD 15) && true))));
  let h50 : Bool := ((g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 22 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 22) && true))));
  let h54 : Bool := ((g.getLsbD 7 && (g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 22 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 22) && true)))))));
  let h66 : Bool := ((g.getLsbD 11 && true) || ((!g.getLsbD 11) && true));
  let h70 : Bool := ((g.getLsbD 7 && (g.getLsbD 11 && (g.getLsbD 16 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 11) && ((!g.getLsbD 16) && true))));
  let h80 : Bool := ((g.getLsbD 23 && true) || ((!g.getLsbD 23) && true));
  let h82 : Bool := ((g.getLsbD 9 && (g.getLsbD 11 && (g.getLsbD 23 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 11) && ((!g.getLsbD 23) && true))));
  let h84 : Bool := ((g.getLsbD 14 && (g.getLsbD 16 && (g.getLsbD 23 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 16) && ((!g.getLsbD 23) && true))));
  let h86 : Bool := ((g.getLsbD 7 && (g.getLsbD 9 && (g.getLsbD 11 && (g.getLsbD 14 && (g.getLsbD 16 && (g.getLsbD 23 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 9) && ((!g.getLsbD 11) && ((!g.getLsbD 14) && ((!g.getLsbD 16) && ((!g.getLsbD 23) && true)))))));
  let h96 : Bool := ((g.getLsbD 25 && true) || ((!g.getLsbD 25) && true));
  let h98 : Bool := ((g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 25 && true))) || ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 25) && true))));
  let h100 : Bool := ((g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 25 && true))) || ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 25) && true))));
  let h102 : Bool := ((g.getLsbD 7 && (g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 25) && true)))))));
  let h112 : Bool := ((g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 25 && true))) || ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 25) && true))));
  let h114 : Bool := ((g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 25) && true)))))));
  let h116 : Bool := ((g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 25) && true)))))));
  let h130 : Bool := ((g.getLsbD 12 && true) || ((!g.getLsbD 12) && true));
  let h132 : Bool := ((g.getLsbD 17 && true) || ((!g.getLsbD 17) && true));
  let h134 : Bool := ((g.getLsbD 7 && (g.getLsbD 12 && (g.getLsbD 17 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 12) && ((!g.getLsbD 17) && true))));
  let h144 : Bool := ((g.getLsbD 24 && true) || ((!g.getLsbD 24) && true));
  let h146 : Bool := ((g.getLsbD 9 && (g.getLsbD 12 && (g.getLsbD 24 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 12) && ((!g.getLsbD 24) && true))));
  let h148 : Bool := ((g.getLsbD 14 && (g.getLsbD 17 && (g.getLsbD 24 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 17) && ((!g.getLsbD 24) && true))));
  let h150 : Bool := ((g.getLsbD 7 && (g.getLsbD 9 && (g.getLsbD 12 && (g.getLsbD 14 && (g.getLsbD 17 && (g.getLsbD 24 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 9) && ((!g.getLsbD 12) && ((!g.getLsbD 14) && ((!g.getLsbD 17) && ((!g.getLsbD 24) && true)))))));
  let h160 : Bool := ((g.getLsbD 26 && true) || ((!g.getLsbD 26) && true));
  let h162 : Bool := ((g.getLsbD 10 && (g.getLsbD 12 && (g.getLsbD 26 && true))) || ((!g.getLsbD 10) && ((!g.getLsbD 12) && ((!g.getLsbD 26) && true))));
  let h164 : Bool := ((g.getLsbD 15 && (g.getLsbD 17 && (g.getLsbD 26 && true))) || ((!g.getLsbD 15) && ((!g.getLsbD 17) && ((!g.getLsbD 26) && true))));
  let h166 : Bool := ((g.getLsbD 7 && (g.getLsbD 10 && (g.getLsbD 12 && (g.getLsbD 15 && (g.getLsbD 17 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 10) && ((!g.getLsbD 12) && ((!g.getLsbD 15) && ((!g.getLsbD 17) && ((!g.getLsbD 26) && true)))))));
  let h176 : Bool := ((g.getLsbD 22 && (g.getLsbD 24 && (g.getLsbD 26 && true))) || ((!g.getLsbD 22) && ((!g.getLsbD 24) && ((!g.getLsbD 26) && true))));
  let h180 : Bool := ((g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 17 && (g.getLsbD 22 && (g.getLsbD 24 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 17) && ((!g.getLsbD 22) && ((!g.getLsbD 24) && ((!g.getLsbD 26) && true)))))));
  let h192 : Bool := ((g.getLsbD 27 && true) || ((!g.getLsbD 27) && true));
  let h196 : Bool := ((g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 27 && true))) || ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 27) && true))));
  let h208 : Bool := ((g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 27 && true))) || ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 27) && true))));
  (((h9 && h38) && h208) || (((h9 && h50) && h196) || (((h9 && h54) && h192) || (((h9 && h66) && h180) || (((h9 && h70) && h176) || (((h9 && h82) && h164) || (((h9 && h86) && h160) || (((h9 && h98) && h148) || (((h9 && h102) && h144) || (((h9 && h114) && h132) || (((h9 && h130) && h116) || (((h9 && h134) && h112) || (((h9 && h146) && h100) || (((h9 && h150) && h96) || (((h9 && h162) && h84) || (((h9 && h166) && h80) || false))))))))))))))))

theorem eightBlock4_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock4.any (testCover8 g)=expandedEightBlock4 g := by
  rfl

def expandedEightBlock5 (g : BitVec 28) : Bool :=
  let h9 : Bool := ((g.getLsbD 2 && true) || ((!g.getLsbD 2) && true));
  let h11 : Bool := ((g.getLsbD 0 && (g.getLsbD 2 && (g.getLsbD 8 && true))) || ((!g.getLsbD 0) && ((!g.getLsbD 2) && ((!g.getLsbD 8) && true))));
  let h13 : Bool := ((g.getLsbD 1 && (g.getLsbD 2 && (g.getLsbD 13 && true))) || ((!g.getLsbD 1) && ((!g.getLsbD 2) && ((!g.getLsbD 13) && true))));
  let h18 : Bool := ((g.getLsbD 9 && true) || ((!g.getLsbD 9) && true));
  let h20 : Bool := ((g.getLsbD 14 && true) || ((!g.getLsbD 14) && true));
  let h36 : Bool := ((g.getLsbD 15 && true) || ((!g.getLsbD 15) && true));
  let h48 : Bool := ((g.getLsbD 22 && true) || ((!g.getLsbD 22) && true));
  let h52 : Bool := ((g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 22 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 22) && true))));
  let h68 : Bool := ((g.getLsbD 16 && true) || ((!g.getLsbD 16) && true));
  let h80 : Bool := ((g.getLsbD 23 && true) || ((!g.getLsbD 23) && true));
  let h84 : Bool := ((g.getLsbD 14 && (g.getLsbD 16 && (g.getLsbD 23 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 16) && ((!g.getLsbD 23) && true))));
  let h96 : Bool := ((g.getLsbD 25 && true) || ((!g.getLsbD 25) && true));
  let h100 : Bool := ((g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 25 && true))) || ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 25) && true))));
  let h112 : Bool := ((g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 25 && true))) || ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 25) && true))));
  let h132 : Bool := ((g.getLsbD 17 && true) || ((!g.getLsbD 17) && true));
  let h144 : Bool := ((g.getLsbD 24 && true) || ((!g.getLsbD 24) && true));
  let h148 : Bool := ((g.getLsbD 14 && (g.getLsbD 17 && (g.getLsbD 24 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 17) && ((!g.getLsbD 24) && true))));
  let h160 : Bool := ((g.getLsbD 26 && true) || ((!g.getLsbD 26) && true));
  let h164 : Bool := ((g.getLsbD 15 && (g.getLsbD 17 && (g.getLsbD 26 && true))) || ((!g.getLsbD 15) && ((!g.getLsbD 17) && ((!g.getLsbD 26) && true))));
  let h176 : Bool := ((g.getLsbD 22 && (g.getLsbD 24 && (g.getLsbD 26 && true))) || ((!g.getLsbD 22) && ((!g.getLsbD 24) && ((!g.getLsbD 26) && true))));
  let h178 : Bool := ((g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 12 && (g.getLsbD 22 && (g.getLsbD 24 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 12) && ((!g.getLsbD 22) && ((!g.getLsbD 24) && ((!g.getLsbD 26) && true)))))));
  let h192 : Bool := ((g.getLsbD 27 && true) || ((!g.getLsbD 27) && true));
  let h194 : Bool := ((g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 27 && true))) || ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 27) && true))));
  let h196 : Bool := ((g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 27 && true))) || ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 27) && true))));
  let h198 : Bool := ((g.getLsbD 7 && (g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 27) && true)))))));
  let h208 : Bool := ((g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 27 && true))) || ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 27) && true))));
  let h210 : Bool := ((g.getLsbD 9 && (g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 9) && ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 27) && true)))))));
  let h224 : Bool := ((g.getLsbD 25 && (g.getLsbD 26 && (g.getLsbD 27 && true))) || ((!g.getLsbD 25) && ((!g.getLsbD 26) && ((!g.getLsbD 27) && true))));
  let h226 : Bool := ((g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 25 && (g.getLsbD 26 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 25) && ((!g.getLsbD 26) && ((!g.getLsbD 27) && true)))))));
  (((h9 && h178) && h68) || (((h9 && h194) && h52) || (((h9 && h198) && h48) || (((h9 && h210) && h36) || (((h9 && h226) && h20) || (((h11 && h20) && h224) || (((h11 && h36) && h208) || (((h11 && h52) && h192) || (((h11 && h68) && h176) || (((h11 && h84) && h160) || (((h11 && h100) && h144) || (((h11 && h132) && h112) || (((h11 && h148) && h96) || (((h11 && h164) && h80) || (((h11 && h196) && h48) || (((h13 && h18) && h224) || false))))))))))))))))

theorem eightBlock5_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock5.any (testCover8 g)=expandedEightBlock5 g := by
  rfl

def expandedEightBlock6 (g : BitVec 28) : Bool :=
  let h6 : Bool := ((g.getLsbD 7 && true) || ((!g.getLsbD 7) && true));
  let h10 : Bool := ((g.getLsbD 8 && true) || ((!g.getLsbD 8) && true));
  let h13 : Bool := ((g.getLsbD 1 && (g.getLsbD 2 && (g.getLsbD 13 && true))) || ((!g.getLsbD 1) && ((!g.getLsbD 2) && ((!g.getLsbD 13) && true))));
  let h14 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 13 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 13) && true))));
  let h15 : Bool := ((g.getLsbD 0 && (g.getLsbD 1 && (g.getLsbD 2 && (g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 13 && true)))))) || ((!g.getLsbD 0) && ((!g.getLsbD 1) && ((!g.getLsbD 2) && ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 13) && true)))))));
  let h17 : Bool := ((g.getLsbD 3 && true) || ((!g.getLsbD 3) && true));
  let h34 : Bool := ((g.getLsbD 10 && true) || ((!g.getLsbD 10) && true));
  let h48 : Bool := ((g.getLsbD 22 && true) || ((!g.getLsbD 22) && true));
  let h50 : Bool := ((g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 22 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 22) && true))));
  let h66 : Bool := ((g.getLsbD 11 && true) || ((!g.getLsbD 11) && true));
  let h80 : Bool := ((g.getLsbD 23 && true) || ((!g.getLsbD 23) && true));
  let h82 : Bool := ((g.getLsbD 9 && (g.getLsbD 11 && (g.getLsbD 23 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 11) && ((!g.getLsbD 23) && true))));
  let h96 : Bool := ((g.getLsbD 25 && true) || ((!g.getLsbD 25) && true));
  let h98 : Bool := ((g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 25 && true))) || ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 25) && true))));
  let h112 : Bool := ((g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 25 && true))) || ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 25) && true))));
  let h130 : Bool := ((g.getLsbD 12 && true) || ((!g.getLsbD 12) && true));
  let h144 : Bool := ((g.getLsbD 24 && true) || ((!g.getLsbD 24) && true));
  let h146 : Bool := ((g.getLsbD 9 && (g.getLsbD 12 && (g.getLsbD 24 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 12) && ((!g.getLsbD 24) && true))));
  let h160 : Bool := ((g.getLsbD 26 && true) || ((!g.getLsbD 26) && true));
  let h162 : Bool := ((g.getLsbD 10 && (g.getLsbD 12 && (g.getLsbD 26 && true))) || ((!g.getLsbD 10) && ((!g.getLsbD 12) && ((!g.getLsbD 26) && true))));
  let h176 : Bool := ((g.getLsbD 22 && (g.getLsbD 24 && (g.getLsbD 26 && true))) || ((!g.getLsbD 22) && ((!g.getLsbD 24) && ((!g.getLsbD 26) && true))));
  let h192 : Bool := ((g.getLsbD 27 && true) || ((!g.getLsbD 27) && true));
  let h194 : Bool := ((g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 27 && true))) || ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 27) && true))));
  let h204 : Bool := ((g.getLsbD 13 && (g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 13) && ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 27) && true)))))));
  let h208 : Bool := ((g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 27 && true))) || ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 27) && true))));
  let h224 : Bool := ((g.getLsbD 25 && (g.getLsbD 26 && (g.getLsbD 27 && true))) || ((!g.getLsbD 25) && ((!g.getLsbD 26) && ((!g.getLsbD 27) && true))));
  let h228 : Bool := ((g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 25 && (g.getLsbD 26 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 25) && ((!g.getLsbD 26) && ((!g.getLsbD 27) && true)))))));
  let h232 : Bool := ((g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 25 && (g.getLsbD 26 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 25) && ((!g.getLsbD 26) && ((!g.getLsbD 27) && true)))))));
  (((h13 && h34) && h208) || (((h13 && h50) && h192) || (((h13 && h66) && h176) || (((h13 && h82) && h160) || (((h13 && h98) && h144) || (((h13 && h130) && h112) || (((h13 && h146) && h96) || (((h13 && h162) && h80) || (((h13 && h194) && h48) || (((h15 && h48) && h192) || (((h15 && h80) && h160) || (((h15 && h144) && h96) || (((h17 && h6) && h232) || (((h17 && h10) && h228) || (((h17 && h14) && h224) || (((h17 && h34) && h204) || false))))))))))))))))

theorem eightBlock6_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock6.any (testCover8 g)=expandedEightBlock6 g := by
  rfl

def expandedEightBlock7 (g : BitVec 28) : Bool :=
  let h17 : Bool := ((g.getLsbD 3 && true) || ((!g.getLsbD 3) && true));
  let h38 : Bool := ((g.getLsbD 7 && (g.getLsbD 10 && (g.getLsbD 15 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 10) && ((!g.getLsbD 15) && true))));
  let h42 : Bool := ((g.getLsbD 8 && (g.getLsbD 10 && (g.getLsbD 19 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 10) && ((!g.getLsbD 19) && true))));
  let h46 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 10 && (g.getLsbD 13 && (g.getLsbD 15 && (g.getLsbD 19 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 10) && ((!g.getLsbD 13) && ((!g.getLsbD 15) && ((!g.getLsbD 19) && true)))))));
  let h66 : Bool := ((g.getLsbD 11 && true) || ((!g.getLsbD 11) && true));
  let h70 : Bool := ((g.getLsbD 7 && (g.getLsbD 11 && (g.getLsbD 16 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 11) && ((!g.getLsbD 16) && true))));
  let h72 : Bool := ((g.getLsbD 20 && true) || ((!g.getLsbD 20) && true));
  let h74 : Bool := ((g.getLsbD 8 && (g.getLsbD 11 && (g.getLsbD 20 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 11) && ((!g.getLsbD 20) && true))));
  let h76 : Bool := ((g.getLsbD 13 && (g.getLsbD 16 && (g.getLsbD 20 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 16) && ((!g.getLsbD 20) && true))));
  let h78 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 11 && (g.getLsbD 13 && (g.getLsbD 16 && (g.getLsbD 20 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 11) && ((!g.getLsbD 13) && ((!g.getLsbD 16) && ((!g.getLsbD 20) && true)))))));
  let h96 : Bool := ((g.getLsbD 25 && true) || ((!g.getLsbD 25) && true));
  let h98 : Bool := ((g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 25 && true))) || ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 25) && true))));
  let h100 : Bool := ((g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 25 && true))) || ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 25) && true))));
  let h102 : Bool := ((g.getLsbD 7 && (g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 25) && true)))))));
  let h104 : Bool := ((g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 25 && true))) || ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 25) && true))));
  let h106 : Bool := ((g.getLsbD 8 && (g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 8) && ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 25) && true)))))));
  let h108 : Bool := ((g.getLsbD 13 && (g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 13) && ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 25) && true)))))));
  let h130 : Bool := ((g.getLsbD 12 && true) || ((!g.getLsbD 12) && true));
  let h132 : Bool := ((g.getLsbD 17 && true) || ((!g.getLsbD 17) && true));
  let h134 : Bool := ((g.getLsbD 7 && (g.getLsbD 12 && (g.getLsbD 17 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 12) && ((!g.getLsbD 17) && true))));
  let h136 : Bool := ((g.getLsbD 21 && true) || ((!g.getLsbD 21) && true));
  let h138 : Bool := ((g.getLsbD 8 && (g.getLsbD 12 && (g.getLsbD 21 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 12) && ((!g.getLsbD 21) && true))));
  let h140 : Bool := ((g.getLsbD 13 && (g.getLsbD 17 && (g.getLsbD 21 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 17) && ((!g.getLsbD 21) && true))));
  let h142 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 12 && (g.getLsbD 13 && (g.getLsbD 17 && (g.getLsbD 21 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 12) && ((!g.getLsbD 13) && ((!g.getLsbD 17) && ((!g.getLsbD 21) && true)))))));
  let h160 : Bool := ((g.getLsbD 26 && true) || ((!g.getLsbD 26) && true));
  let h162 : Bool := ((g.getLsbD 10 && (g.getLsbD 12 && (g.getLsbD 26 && true))) || ((!g.getLsbD 10) && ((!g.getLsbD 12) && ((!g.getLsbD 26) && true))));
  let h164 : Bool := ((g.getLsbD 15 && (g.getLsbD 17 && (g.getLsbD 26 && true))) || ((!g.getLsbD 15) && ((!g.getLsbD 17) && ((!g.getLsbD 26) && true))));
  let h166 : Bool := ((g.getLsbD 7 && (g.getLsbD 10 && (g.getLsbD 12 && (g.getLsbD 15 && (g.getLsbD 17 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 10) && ((!g.getLsbD 12) && ((!g.getLsbD 15) && ((!g.getLsbD 17) && ((!g.getLsbD 26) && true)))))));
  let h168 : Bool := ((g.getLsbD 19 && (g.getLsbD 21 && (g.getLsbD 26 && true))) || ((!g.getLsbD 19) && ((!g.getLsbD 21) && ((!g.getLsbD 26) && true))));
  let h172 : Bool := ((g.getLsbD 13 && (g.getLsbD 15 && (g.getLsbD 17 && (g.getLsbD 19 && (g.getLsbD 21 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 13) && ((!g.getLsbD 15) && ((!g.getLsbD 17) && ((!g.getLsbD 19) && ((!g.getLsbD 21) && ((!g.getLsbD 26) && true)))))));
  let h192 : Bool := ((g.getLsbD 27 && true) || ((!g.getLsbD 27) && true));
  let h196 : Bool := ((g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 27 && true))) || ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 27) && true))));
  let h200 : Bool := ((g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 27 && true))) || ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 27) && true))));
  (((h17 && h38) && h200) || (((h17 && h42) && h196) || (((h17 && h46) && h192) || (((h17 && h66) && h172) || (((h17 && h70) && h168) || (((h17 && h74) && h164) || (((h17 && h78) && h160) || (((h17 && h98) && h140) || (((h17 && h102) && h136) || (((h17 && h106) && h132) || (((h17 && h130) && h108) || (((h17 && h134) && h104) || (((h17 && h138) && h100) || (((h17 && h142) && h96) || (((h17 && h162) && h76) || (((h17 && h166) && h72) || false))))))))))))))))

theorem eightBlock7_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock7.any (testCover8 g)=expandedEightBlock7 g := by
  rfl

def expandedEightBlock8 (g : BitVec 28) : Bool :=
  let h10 : Bool := ((g.getLsbD 8 && true) || ((!g.getLsbD 8) && true));
  let h12 : Bool := ((g.getLsbD 13 && true) || ((!g.getLsbD 13) && true));
  let h17 : Bool := ((g.getLsbD 3 && true) || ((!g.getLsbD 3) && true));
  let h19 : Bool := ((g.getLsbD 0 && (g.getLsbD 3 && (g.getLsbD 9 && true))) || ((!g.getLsbD 0) && ((!g.getLsbD 3) && ((!g.getLsbD 9) && true))));
  let h21 : Bool := ((g.getLsbD 1 && (g.getLsbD 3 && (g.getLsbD 14 && true))) || ((!g.getLsbD 1) && ((!g.getLsbD 3) && ((!g.getLsbD 14) && true))));
  let h36 : Bool := ((g.getLsbD 15 && true) || ((!g.getLsbD 15) && true));
  let h40 : Bool := ((g.getLsbD 19 && true) || ((!g.getLsbD 19) && true));
  let h44 : Bool := ((g.getLsbD 13 && (g.getLsbD 15 && (g.getLsbD 19 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 15) && ((!g.getLsbD 19) && true))));
  let h68 : Bool := ((g.getLsbD 16 && true) || ((!g.getLsbD 16) && true));
  let h72 : Bool := ((g.getLsbD 20 && true) || ((!g.getLsbD 20) && true));
  let h76 : Bool := ((g.getLsbD 13 && (g.getLsbD 16 && (g.getLsbD 20 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 16) && ((!g.getLsbD 20) && true))));
  let h96 : Bool := ((g.getLsbD 25 && true) || ((!g.getLsbD 25) && true));
  let h100 : Bool := ((g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 25 && true))) || ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 25) && true))));
  let h104 : Bool := ((g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 25 && true))) || ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 25) && true))));
  let h132 : Bool := ((g.getLsbD 17 && true) || ((!g.getLsbD 17) && true));
  let h136 : Bool := ((g.getLsbD 21 && true) || ((!g.getLsbD 21) && true));
  let h140 : Bool := ((g.getLsbD 13 && (g.getLsbD 17 && (g.getLsbD 21 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 17) && ((!g.getLsbD 21) && true))));
  let h160 : Bool := ((g.getLsbD 26 && true) || ((!g.getLsbD 26) && true));
  let h164 : Bool := ((g.getLsbD 15 && (g.getLsbD 17 && (g.getLsbD 26 && true))) || ((!g.getLsbD 15) && ((!g.getLsbD 17) && ((!g.getLsbD 26) && true))));
  let h168 : Bool := ((g.getLsbD 19 && (g.getLsbD 21 && (g.getLsbD 26 && true))) || ((!g.getLsbD 19) && ((!g.getLsbD 21) && ((!g.getLsbD 26) && true))));
  let h170 : Bool := ((g.getLsbD 8 && (g.getLsbD 10 && (g.getLsbD 12 && (g.getLsbD 19 && (g.getLsbD 21 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 8) && ((!g.getLsbD 10) && ((!g.getLsbD 12) && ((!g.getLsbD 19) && ((!g.getLsbD 21) && ((!g.getLsbD 26) && true)))))));
  let h192 : Bool := ((g.getLsbD 27 && true) || ((!g.getLsbD 27) && true));
  let h194 : Bool := ((g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 27 && true))) || ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 27) && true))));
  let h196 : Bool := ((g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 27 && true))) || ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 27) && true))));
  let h198 : Bool := ((g.getLsbD 7 && (g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 27) && true)))))));
  let h200 : Bool := ((g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 27 && true))) || ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 27) && true))));
  let h202 : Bool := ((g.getLsbD 8 && (g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 8) && ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 27) && true)))))));
  let h224 : Bool := ((g.getLsbD 25 && (g.getLsbD 26 && (g.getLsbD 27 && true))) || ((!g.getLsbD 25) && ((!g.getLsbD 26) && ((!g.getLsbD 27) && true))));
  let h226 : Bool := ((g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 25 && (g.getLsbD 26 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 25) && ((!g.getLsbD 26) && ((!g.getLsbD 27) && true)))))));
  (((h17 && h170) && h68) || (((h17 && h194) && h44) || (((h17 && h198) && h40) || (((h17 && h202) && h36) || (((h17 && h226) && h12) || (((h19 && h12) && h224) || (((h19 && h36) && h200) || (((h19 && h44) && h192) || (((h19 && h68) && h168) || (((h19 && h76) && h160) || (((h19 && h100) && h136) || (((h19 && h132) && h104) || (((h19 && h140) && h96) || (((h19 && h164) && h72) || (((h19 && h196) && h40) || (((h21 && h10) && h224) || false))))))))))))))))

theorem eightBlock8_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock8.any (testCover8 g)=expandedEightBlock8 g := by
  rfl

def expandedEightBlock9 (g : BitVec 28) : Bool :=
  let h6 : Bool := ((g.getLsbD 7 && true) || ((!g.getLsbD 7) && true));
  let h21 : Bool := ((g.getLsbD 1 && (g.getLsbD 3 && (g.getLsbD 14 && true))) || ((!g.getLsbD 1) && ((!g.getLsbD 3) && ((!g.getLsbD 14) && true))));
  let h23 : Bool := ((g.getLsbD 0 && (g.getLsbD 1 && (g.getLsbD 3 && (g.getLsbD 7 && (g.getLsbD 9 && (g.getLsbD 14 && true)))))) || ((!g.getLsbD 0) && ((!g.getLsbD 1) && ((!g.getLsbD 3) && ((!g.getLsbD 7) && ((!g.getLsbD 9) && ((!g.getLsbD 14) && true)))))));
  let h25 : Bool := ((g.getLsbD 2 && (g.getLsbD 3 && (g.getLsbD 18 && true))) || ((!g.getLsbD 2) && ((!g.getLsbD 3) && ((!g.getLsbD 18) && true))));
  let h34 : Bool := ((g.getLsbD 10 && true) || ((!g.getLsbD 10) && true));
  let h38 : Bool := ((g.getLsbD 7 && (g.getLsbD 10 && (g.getLsbD 15 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 10) && ((!g.getLsbD 15) && true))));
  let h40 : Bool := ((g.getLsbD 19 && true) || ((!g.getLsbD 19) && true));
  let h42 : Bool := ((g.getLsbD 8 && (g.getLsbD 10 && (g.getLsbD 19 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 10) && ((!g.getLsbD 19) && true))));
  let h66 : Bool := ((g.getLsbD 11 && true) || ((!g.getLsbD 11) && true));
  let h72 : Bool := ((g.getLsbD 20 && true) || ((!g.getLsbD 20) && true));
  let h74 : Bool := ((g.getLsbD 8 && (g.getLsbD 11 && (g.getLsbD 20 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 11) && ((!g.getLsbD 20) && true))));
  let h96 : Bool := ((g.getLsbD 25 && true) || ((!g.getLsbD 25) && true));
  let h98 : Bool := ((g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 25 && true))) || ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 25) && true))));
  let h104 : Bool := ((g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 25 && true))) || ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 25) && true))));
  let h130 : Bool := ((g.getLsbD 12 && true) || ((!g.getLsbD 12) && true));
  let h136 : Bool := ((g.getLsbD 21 && true) || ((!g.getLsbD 21) && true));
  let h138 : Bool := ((g.getLsbD 8 && (g.getLsbD 12 && (g.getLsbD 21 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 12) && ((!g.getLsbD 21) && true))));
  let h160 : Bool := ((g.getLsbD 26 && true) || ((!g.getLsbD 26) && true));
  let h162 : Bool := ((g.getLsbD 10 && (g.getLsbD 12 && (g.getLsbD 26 && true))) || ((!g.getLsbD 10) && ((!g.getLsbD 12) && ((!g.getLsbD 26) && true))));
  let h164 : Bool := ((g.getLsbD 15 && (g.getLsbD 17 && (g.getLsbD 26 && true))) || ((!g.getLsbD 15) && ((!g.getLsbD 17) && ((!g.getLsbD 26) && true))));
  let h168 : Bool := ((g.getLsbD 19 && (g.getLsbD 21 && (g.getLsbD 26 && true))) || ((!g.getLsbD 19) && ((!g.getLsbD 21) && ((!g.getLsbD 26) && true))));
  let h192 : Bool := ((g.getLsbD 27 && true) || ((!g.getLsbD 27) && true));
  let h194 : Bool := ((g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 27 && true))) || ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 27) && true))));
  let h196 : Bool := ((g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 27 && true))) || ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 27) && true))));
  let h200 : Bool := ((g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 27 && true))) || ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 27) && true))));
  let h224 : Bool := ((g.getLsbD 25 && (g.getLsbD 26 && (g.getLsbD 27 && true))) || ((!g.getLsbD 25) && ((!g.getLsbD 26) && ((!g.getLsbD 27) && true))));
  (((h21 && h34) && h200) || (((h21 && h42) && h192) || (((h21 && h66) && h168) || (((h21 && h74) && h160) || (((h21 && h98) && h136) || (((h21 && h130) && h104) || (((h21 && h138) && h96) || (((h21 && h162) && h72) || (((h21 && h194) && h40) || (((h23 && h40) && h192) || (((h23 && h72) && h160) || (((h23 && h136) && h96) || (((h25 && h6) && h224) || (((h25 && h34) && h196) || (((h25 && h38) && h192) || (((h25 && h66) && h164) || false))))))))))))))))

theorem eightBlock9_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock9.any (testCover8 g)=expandedEightBlock9 g := by
  rfl

def expandedEightBlock10 (g : BitVec 28) : Bool :=
  let h6 : Bool := ((g.getLsbD 7 && true) || ((!g.getLsbD 7) && true));
  let h10 : Bool := ((g.getLsbD 8 && true) || ((!g.getLsbD 8) && true));
  let h14 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 13 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 13) && true))));
  let h18 : Bool := ((g.getLsbD 9 && true) || ((!g.getLsbD 9) && true));
  let h25 : Bool := ((g.getLsbD 2 && (g.getLsbD 3 && (g.getLsbD 18 && true))) || ((!g.getLsbD 2) && ((!g.getLsbD 3) && ((!g.getLsbD 18) && true))));
  let h27 : Bool := ((g.getLsbD 0 && (g.getLsbD 2 && (g.getLsbD 3 && (g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 18 && true)))))) || ((!g.getLsbD 0) && ((!g.getLsbD 2) && ((!g.getLsbD 3) && ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 18) && true)))))));
  let h29 : Bool := ((g.getLsbD 1 && (g.getLsbD 2 && (g.getLsbD 3 && (g.getLsbD 13 && (g.getLsbD 14 && (g.getLsbD 18 && true)))))) || ((!g.getLsbD 1) && ((!g.getLsbD 2) && ((!g.getLsbD 3) && ((!g.getLsbD 13) && ((!g.getLsbD 14) && ((!g.getLsbD 18) && true)))))));
  let h33 : Bool := ((g.getLsbD 4 && true) || ((!g.getLsbD 4) && true));
  let h34 : Bool := ((g.getLsbD 10 && true) || ((!g.getLsbD 10) && true));
  let h36 : Bool := ((g.getLsbD 15 && true) || ((!g.getLsbD 15) && true));
  let h66 : Bool := ((g.getLsbD 11 && true) || ((!g.getLsbD 11) && true));
  let h68 : Bool := ((g.getLsbD 16 && true) || ((!g.getLsbD 16) && true));
  let h70 : Bool := ((g.getLsbD 7 && (g.getLsbD 11 && (g.getLsbD 16 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 11) && ((!g.getLsbD 16) && true))));
  let h96 : Bool := ((g.getLsbD 25 && true) || ((!g.getLsbD 25) && true));
  let h98 : Bool := ((g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 25 && true))) || ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 25) && true))));
  let h100 : Bool := ((g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 25 && true))) || ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 25) && true))));
  let h130 : Bool := ((g.getLsbD 12 && true) || ((!g.getLsbD 12) && true));
  let h132 : Bool := ((g.getLsbD 17 && true) || ((!g.getLsbD 17) && true));
  let h134 : Bool := ((g.getLsbD 7 && (g.getLsbD 12 && (g.getLsbD 17 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 12) && ((!g.getLsbD 17) && true))));
  let h160 : Bool := ((g.getLsbD 26 && true) || ((!g.getLsbD 26) && true));
  let h162 : Bool := ((g.getLsbD 10 && (g.getLsbD 12 && (g.getLsbD 26 && true))) || ((!g.getLsbD 10) && ((!g.getLsbD 12) && ((!g.getLsbD 26) && true))));
  let h192 : Bool := ((g.getLsbD 27 && true) || ((!g.getLsbD 27) && true));
  let h194 : Bool := ((g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 27 && true))) || ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 27) && true))));
  let h204 : Bool := ((g.getLsbD 13 && (g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 13) && ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 27) && true)))))));
  let h208 : Bool := ((g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 27 && true))) || ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 27) && true))));
  let h212 : Bool := ((g.getLsbD 14 && (g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 14) && ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 27) && true)))))));
  let h216 : Bool := ((g.getLsbD 18 && (g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 18) && ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 27) && true)))))));
  (((h25 && h70) && h160) || (((h25 && h98) && h132) || (((h25 && h130) && h100) || (((h25 && h134) && h96) || (((h25 && h162) && h68) || (((h25 && h194) && h36) || (((h27 && h36) && h192) || (((h27 && h68) && h160) || (((h27 && h132) && h96) || (((h29 && h34) && h192) || (((h29 && h66) && h160) || (((h29 && h130) && h96) || (((h33 && h6) && h216) || (((h33 && h10) && h212) || (((h33 && h14) && h208) || (((h33 && h18) && h204) || false))))))))))))))))

theorem eightBlock10_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock10.any (testCover8 g)=expandedEightBlock10 g := by
  rfl

def expandedEightBlock11 (g : BitVec 28) : Bool :=
  let h22 : Bool := ((g.getLsbD 7 && (g.getLsbD 9 && (g.getLsbD 14 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 9) && ((!g.getLsbD 14) && true))));
  let h26 : Bool := ((g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 18 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 18) && true))));
  let h30 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 13 && (g.getLsbD 14 && (g.getLsbD 18 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 13) && ((!g.getLsbD 14) && ((!g.getLsbD 18) && true)))))));
  let h33 : Bool := ((g.getLsbD 4 && true) || ((!g.getLsbD 4) && true));
  let h66 : Bool := ((g.getLsbD 11 && true) || ((!g.getLsbD 11) && true));
  let h70 : Bool := ((g.getLsbD 7 && (g.getLsbD 11 && (g.getLsbD 16 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 11) && ((!g.getLsbD 16) && true))));
  let h72 : Bool := ((g.getLsbD 20 && true) || ((!g.getLsbD 20) && true));
  let h74 : Bool := ((g.getLsbD 8 && (g.getLsbD 11 && (g.getLsbD 20 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 11) && ((!g.getLsbD 20) && true))));
  let h76 : Bool := ((g.getLsbD 13 && (g.getLsbD 16 && (g.getLsbD 20 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 16) && ((!g.getLsbD 20) && true))));
  let h78 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 11 && (g.getLsbD 13 && (g.getLsbD 16 && (g.getLsbD 20 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 11) && ((!g.getLsbD 13) && ((!g.getLsbD 16) && ((!g.getLsbD 20) && true)))))));
  let h80 : Bool := ((g.getLsbD 23 && true) || ((!g.getLsbD 23) && true));
  let h82 : Bool := ((g.getLsbD 9 && (g.getLsbD 11 && (g.getLsbD 23 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 11) && ((!g.getLsbD 23) && true))));
  let h84 : Bool := ((g.getLsbD 14 && (g.getLsbD 16 && (g.getLsbD 23 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 16) && ((!g.getLsbD 23) && true))));
  let h86 : Bool := ((g.getLsbD 7 && (g.getLsbD 9 && (g.getLsbD 11 && (g.getLsbD 14 && (g.getLsbD 16 && (g.getLsbD 23 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 9) && ((!g.getLsbD 11) && ((!g.getLsbD 14) && ((!g.getLsbD 16) && ((!g.getLsbD 23) && true)))))));
  let h88 : Bool := ((g.getLsbD 18 && (g.getLsbD 20 && (g.getLsbD 23 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 20) && ((!g.getLsbD 23) && true))));
  let h90 : Bool := ((g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 11 && (g.getLsbD 18 && (g.getLsbD 20 && (g.getLsbD 23 && true)))))) || ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 11) && ((!g.getLsbD 18) && ((!g.getLsbD 20) && ((!g.getLsbD 23) && true)))))));
  let h92 : Bool := ((g.getLsbD 13 && (g.getLsbD 14 && (g.getLsbD 16 && (g.getLsbD 18 && (g.getLsbD 20 && (g.getLsbD 23 && true)))))) || ((!g.getLsbD 13) && ((!g.getLsbD 14) && ((!g.getLsbD 16) && ((!g.getLsbD 18) && ((!g.getLsbD 20) && ((!g.getLsbD 23) && true)))))));
  let h130 : Bool := ((g.getLsbD 12 && true) || ((!g.getLsbD 12) && true));
  let h132 : Bool := ((g.getLsbD 17 && true) || ((!g.getLsbD 17) && true));
  let h134 : Bool := ((g.getLsbD 7 && (g.getLsbD 12 && (g.getLsbD 17 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 12) && ((!g.getLsbD 17) && true))));
  let h136 : Bool := ((g.getLsbD 21 && true) || ((!g.getLsbD 21) && true));
  let h138 : Bool := ((g.getLsbD 8 && (g.getLsbD 12 && (g.getLsbD 21 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 12) && ((!g.getLsbD 21) && true))));
  let h140 : Bool := ((g.getLsbD 13 && (g.getLsbD 17 && (g.getLsbD 21 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 17) && ((!g.getLsbD 21) && true))));
  let h142 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 12 && (g.getLsbD 13 && (g.getLsbD 17 && (g.getLsbD 21 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 12) && ((!g.getLsbD 13) && ((!g.getLsbD 17) && ((!g.getLsbD 21) && true)))))));
  let h144 : Bool := ((g.getLsbD 24 && true) || ((!g.getLsbD 24) && true));
  let h146 : Bool := ((g.getLsbD 9 && (g.getLsbD 12 && (g.getLsbD 24 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 12) && ((!g.getLsbD 24) && true))));
  let h148 : Bool := ((g.getLsbD 14 && (g.getLsbD 17 && (g.getLsbD 24 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 17) && ((!g.getLsbD 24) && true))));
  let h150 : Bool := ((g.getLsbD 7 && (g.getLsbD 9 && (g.getLsbD 12 && (g.getLsbD 14 && (g.getLsbD 17 && (g.getLsbD 24 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 9) && ((!g.getLsbD 12) && ((!g.getLsbD 14) && ((!g.getLsbD 17) && ((!g.getLsbD 24) && true)))))));
  let h152 : Bool := ((g.getLsbD 18 && (g.getLsbD 21 && (g.getLsbD 24 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 21) && ((!g.getLsbD 24) && true))));
  let h156 : Bool := ((g.getLsbD 13 && (g.getLsbD 14 && (g.getLsbD 17 && (g.getLsbD 18 && (g.getLsbD 21 && (g.getLsbD 24 && true)))))) || ((!g.getLsbD 13) && ((!g.getLsbD 14) && ((!g.getLsbD 17) && ((!g.getLsbD 18) && ((!g.getLsbD 21) && ((!g.getLsbD 24) && true)))))));
  let h192 : Bool := ((g.getLsbD 27 && true) || ((!g.getLsbD 27) && true));
  let h196 : Bool := ((g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 27 && true))) || ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 27) && true))));
  let h200 : Bool := ((g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 27 && true))) || ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 27) && true))));
  (((h33 && h22) && h200) || (((h33 && h26) && h196) || (((h33 && h30) && h192) || (((h33 && h66) && h156) || (((h33 && h70) && h152) || (((h33 && h74) && h148) || (((h33 && h78) && h144) || (((h33 && h82) && h140) || (((h33 && h86) && h136) || (((h33 && h90) && h132) || (((h33 && h130) && h92) || (((h33 && h134) && h88) || (((h33 && h138) && h84) || (((h33 && h142) && h80) || (((h33 && h146) && h76) || (((h33 && h150) && h72) || false))))))))))))))))

theorem eightBlock11_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock11.any (testCover8 g)=expandedEightBlock11 g := by
  rfl

def expandedEightBlock12 (g : BitVec 28) : Bool :=
  let h10 : Bool := ((g.getLsbD 8 && true) || ((!g.getLsbD 8) && true));
  let h12 : Bool := ((g.getLsbD 13 && true) || ((!g.getLsbD 13) && true));
  let h20 : Bool := ((g.getLsbD 14 && true) || ((!g.getLsbD 14) && true));
  let h24 : Bool := ((g.getLsbD 18 && true) || ((!g.getLsbD 18) && true));
  let h28 : Bool := ((g.getLsbD 13 && (g.getLsbD 14 && (g.getLsbD 18 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 14) && ((!g.getLsbD 18) && true))));
  let h33 : Bool := ((g.getLsbD 4 && true) || ((!g.getLsbD 4) && true));
  let h35 : Bool := ((g.getLsbD 0 && (g.getLsbD 4 && (g.getLsbD 10 && true))) || ((!g.getLsbD 0) && ((!g.getLsbD 4) && ((!g.getLsbD 10) && true))));
  let h37 : Bool := ((g.getLsbD 1 && (g.getLsbD 4 && (g.getLsbD 15 && true))) || ((!g.getLsbD 1) && ((!g.getLsbD 4) && ((!g.getLsbD 15) && true))));
  let h68 : Bool := ((g.getLsbD 16 && true) || ((!g.getLsbD 16) && true));
  let h72 : Bool := ((g.getLsbD 20 && true) || ((!g.getLsbD 20) && true));
  let h76 : Bool := ((g.getLsbD 13 && (g.getLsbD 16 && (g.getLsbD 20 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 16) && ((!g.getLsbD 20) && true))));
  let h80 : Bool := ((g.getLsbD 23 && true) || ((!g.getLsbD 23) && true));
  let h84 : Bool := ((g.getLsbD 14 && (g.getLsbD 16 && (g.getLsbD 23 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 16) && ((!g.getLsbD 23) && true))));
  let h88 : Bool := ((g.getLsbD 18 && (g.getLsbD 20 && (g.getLsbD 23 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 20) && ((!g.getLsbD 23) && true))));
  let h132 : Bool := ((g.getLsbD 17 && true) || ((!g.getLsbD 17) && true));
  let h136 : Bool := ((g.getLsbD 21 && true) || ((!g.getLsbD 21) && true));
  let h140 : Bool := ((g.getLsbD 13 && (g.getLsbD 17 && (g.getLsbD 21 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 17) && ((!g.getLsbD 21) && true))));
  let h144 : Bool := ((g.getLsbD 24 && true) || ((!g.getLsbD 24) && true));
  let h148 : Bool := ((g.getLsbD 14 && (g.getLsbD 17 && (g.getLsbD 24 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 17) && ((!g.getLsbD 24) && true))));
  let h152 : Bool := ((g.getLsbD 18 && (g.getLsbD 21 && (g.getLsbD 24 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 21) && ((!g.getLsbD 24) && true))));
  let h154 : Bool := ((g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 12 && (g.getLsbD 18 && (g.getLsbD 21 && (g.getLsbD 24 && true)))))) || ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 12) && ((!g.getLsbD 18) && ((!g.getLsbD 21) && ((!g.getLsbD 24) && true)))))));
  let h192 : Bool := ((g.getLsbD 27 && true) || ((!g.getLsbD 27) && true));
  let h194 : Bool := ((g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 27 && true))) || ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 27) && true))));
  let h196 : Bool := ((g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 27 && true))) || ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 27) && true))));
  let h198 : Bool := ((g.getLsbD 7 && (g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 27) && true)))))));
  let h200 : Bool := ((g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 27 && true))) || ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 27) && true))));
  let h202 : Bool := ((g.getLsbD 8 && (g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 8) && ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 27) && true)))))));
  let h208 : Bool := ((g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 27 && true))) || ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 27) && true))));
  let h210 : Bool := ((g.getLsbD 9 && (g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 9) && ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 27) && true)))))));
  (((h33 && h154) && h68) || (((h33 && h194) && h28) || (((h33 && h198) && h24) || (((h33 && h202) && h20) || (((h33 && h210) && h12) || (((h35 && h12) && h208) || (((h35 && h20) && h200) || (((h35 && h28) && h192) || (((h35 && h68) && h152) || (((h35 && h76) && h144) || (((h35 && h84) && h136) || (((h35 && h132) && h88) || (((h35 && h140) && h80) || (((h35 && h148) && h72) || (((h35 && h196) && h24) || (((h37 && h10) && h208) || false))))))))))))))))

theorem eightBlock12_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock12.any (testCover8 g)=expandedEightBlock12 g := by
  rfl

def expandedEightBlock13 (g : BitVec 28) : Bool :=
  let h6 : Bool := ((g.getLsbD 7 && true) || ((!g.getLsbD 7) && true));
  let h18 : Bool := ((g.getLsbD 9 && true) || ((!g.getLsbD 9) && true));
  let h22 : Bool := ((g.getLsbD 7 && (g.getLsbD 9 && (g.getLsbD 14 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 9) && ((!g.getLsbD 14) && true))));
  let h24 : Bool := ((g.getLsbD 18 && true) || ((!g.getLsbD 18) && true));
  let h26 : Bool := ((g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 18 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 18) && true))));
  let h37 : Bool := ((g.getLsbD 1 && (g.getLsbD 4 && (g.getLsbD 15 && true))) || ((!g.getLsbD 1) && ((!g.getLsbD 4) && ((!g.getLsbD 15) && true))));
  let h39 : Bool := ((g.getLsbD 0 && (g.getLsbD 1 && (g.getLsbD 4 && (g.getLsbD 7 && (g.getLsbD 10 && (g.getLsbD 15 && true)))))) || ((!g.getLsbD 0) && ((!g.getLsbD 1) && ((!g.getLsbD 4) && ((!g.getLsbD 7) && ((!g.getLsbD 10) && ((!g.getLsbD 15) && true)))))));
  let h41 : Bool := ((g.getLsbD 2 && (g.getLsbD 4 && (g.getLsbD 19 && true))) || ((!g.getLsbD 2) && ((!g.getLsbD 4) && ((!g.getLsbD 19) && true))));
  let h66 : Bool := ((g.getLsbD 11 && true) || ((!g.getLsbD 11) && true));
  let h72 : Bool := ((g.getLsbD 20 && true) || ((!g.getLsbD 20) && true));
  let h74 : Bool := ((g.getLsbD 8 && (g.getLsbD 11 && (g.getLsbD 20 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 11) && ((!g.getLsbD 20) && true))));
  let h80 : Bool := ((g.getLsbD 23 && true) || ((!g.getLsbD 23) && true));
  let h82 : Bool := ((g.getLsbD 9 && (g.getLsbD 11 && (g.getLsbD 23 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 11) && ((!g.getLsbD 23) && true))));
  let h88 : Bool := ((g.getLsbD 18 && (g.getLsbD 20 && (g.getLsbD 23 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 20) && ((!g.getLsbD 23) && true))));
  let h130 : Bool := ((g.getLsbD 12 && true) || ((!g.getLsbD 12) && true));
  let h136 : Bool := ((g.getLsbD 21 && true) || ((!g.getLsbD 21) && true));
  let h138 : Bool := ((g.getLsbD 8 && (g.getLsbD 12 && (g.getLsbD 21 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 12) && ((!g.getLsbD 21) && true))));
  let h144 : Bool := ((g.getLsbD 24 && true) || ((!g.getLsbD 24) && true));
  let h146 : Bool := ((g.getLsbD 9 && (g.getLsbD 12 && (g.getLsbD 24 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 12) && ((!g.getLsbD 24) && true))));
  let h148 : Bool := ((g.getLsbD 14 && (g.getLsbD 17 && (g.getLsbD 24 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 17) && ((!g.getLsbD 24) && true))));
  let h152 : Bool := ((g.getLsbD 18 && (g.getLsbD 21 && (g.getLsbD 24 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 21) && ((!g.getLsbD 24) && true))));
  let h192 : Bool := ((g.getLsbD 27 && true) || ((!g.getLsbD 27) && true));
  let h194 : Bool := ((g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 27 && true))) || ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 27) && true))));
  let h196 : Bool := ((g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 27 && true))) || ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 27) && true))));
  let h200 : Bool := ((g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 27 && true))) || ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 27) && true))));
  let h208 : Bool := ((g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 27 && true))) || ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 27) && true))));
  (((h37 && h18) && h200) || (((h37 && h26) && h192) || (((h37 && h66) && h152) || (((h37 && h74) && h144) || (((h37 && h82) && h136) || (((h37 && h130) && h88) || (((h37 && h138) && h80) || (((h37 && h146) && h72) || (((h37 && h194) && h24) || (((h39 && h24) && h192) || (((h39 && h72) && h144) || (((h39 && h136) && h80) || (((h41 && h6) && h208) || (((h41 && h18) && h196) || (((h41 && h22) && h192) || (((h41 && h66) && h148) || false))))))))))))))))

theorem eightBlock13_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock13.any (testCover8 g)=expandedEightBlock13 g := by
  rfl

def expandedEightBlock14 (g : BitVec 28) : Bool :=
  let h6 : Bool := ((g.getLsbD 7 && true) || ((!g.getLsbD 7) && true));
  let h10 : Bool := ((g.getLsbD 8 && true) || ((!g.getLsbD 8) && true));
  let h14 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 13 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 13) && true))));
  let h18 : Bool := ((g.getLsbD 9 && true) || ((!g.getLsbD 9) && true));
  let h20 : Bool := ((g.getLsbD 14 && true) || ((!g.getLsbD 14) && true));
  let h41 : Bool := ((g.getLsbD 2 && (g.getLsbD 4 && (g.getLsbD 19 && true))) || ((!g.getLsbD 2) && ((!g.getLsbD 4) && ((!g.getLsbD 19) && true))));
  let h43 : Bool := ((g.getLsbD 0 && (g.getLsbD 2 && (g.getLsbD 4 && (g.getLsbD 8 && (g.getLsbD 10 && (g.getLsbD 19 && true)))))) || ((!g.getLsbD 0) && ((!g.getLsbD 2) && ((!g.getLsbD 4) && ((!g.getLsbD 8) && ((!g.getLsbD 10) && ((!g.getLsbD 19) && true)))))));
  let h45 : Bool := ((g.getLsbD 1 && (g.getLsbD 2 && (g.getLsbD 4 && (g.getLsbD 13 && (g.getLsbD 15 && (g.getLsbD 19 && true)))))) || ((!g.getLsbD 1) && ((!g.getLsbD 2) && ((!g.getLsbD 4) && ((!g.getLsbD 13) && ((!g.getLsbD 15) && ((!g.getLsbD 19) && true)))))));
  let h49 : Bool := ((g.getLsbD 3 && (g.getLsbD 4 && (g.getLsbD 22 && true))) || ((!g.getLsbD 3) && ((!g.getLsbD 4) && ((!g.getLsbD 22) && true))));
  let h66 : Bool := ((g.getLsbD 11 && true) || ((!g.getLsbD 11) && true));
  let h68 : Bool := ((g.getLsbD 16 && true) || ((!g.getLsbD 16) && true));
  let h70 : Bool := ((g.getLsbD 7 && (g.getLsbD 11 && (g.getLsbD 16 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 11) && ((!g.getLsbD 16) && true))));
  let h80 : Bool := ((g.getLsbD 23 && true) || ((!g.getLsbD 23) && true));
  let h82 : Bool := ((g.getLsbD 9 && (g.getLsbD 11 && (g.getLsbD 23 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 11) && ((!g.getLsbD 23) && true))));
  let h84 : Bool := ((g.getLsbD 14 && (g.getLsbD 16 && (g.getLsbD 23 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 16) && ((!g.getLsbD 23) && true))));
  let h130 : Bool := ((g.getLsbD 12 && true) || ((!g.getLsbD 12) && true));
  let h132 : Bool := ((g.getLsbD 17 && true) || ((!g.getLsbD 17) && true));
  let h134 : Bool := ((g.getLsbD 7 && (g.getLsbD 12 && (g.getLsbD 17 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 12) && ((!g.getLsbD 17) && true))));
  let h140 : Bool := ((g.getLsbD 13 && (g.getLsbD 17 && (g.getLsbD 21 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 17) && ((!g.getLsbD 21) && true))));
  let h144 : Bool := ((g.getLsbD 24 && true) || ((!g.getLsbD 24) && true));
  let h146 : Bool := ((g.getLsbD 9 && (g.getLsbD 12 && (g.getLsbD 24 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 12) && ((!g.getLsbD 24) && true))));
  let h192 : Bool := ((g.getLsbD 27 && true) || ((!g.getLsbD 27) && true));
  let h194 : Bool := ((g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 27 && true))) || ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 27) && true))));
  let h196 : Bool := ((g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 27 && true))) || ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 27) && true))));
  let h200 : Bool := ((g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 27 && true))) || ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 27) && true))));
  (((h41 && h70) && h144) || (((h41 && h82) && h132) || (((h41 && h130) && h84) || (((h41 && h134) && h80) || (((h41 && h146) && h68) || (((h41 && h194) && h20) || (((h43 && h20) && h192) || (((h43 && h68) && h144) || (((h43 && h132) && h80) || (((h45 && h18) && h192) || (((h45 && h66) && h144) || (((h45 && h130) && h80) || (((h49 && h6) && h200) || (((h49 && h10) && h196) || (((h49 && h14) && h192) || (((h49 && h66) && h140) || false))))))))))))))))

theorem eightBlock14_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock14.any (testCover8 g)=expandedEightBlock14 g := by
  rfl

def expandedEightBlock15 (g : BitVec 28) : Bool :=
  let h6 : Bool := ((g.getLsbD 7 && true) || ((!g.getLsbD 7) && true));
  let h10 : Bool := ((g.getLsbD 8 && true) || ((!g.getLsbD 8) && true));
  let h12 : Bool := ((g.getLsbD 13 && true) || ((!g.getLsbD 13) && true));
  let h49 : Bool := ((g.getLsbD 3 && (g.getLsbD 4 && (g.getLsbD 22 && true))) || ((!g.getLsbD 3) && ((!g.getLsbD 4) && ((!g.getLsbD 22) && true))));
  let h51 : Bool := ((g.getLsbD 0 && (g.getLsbD 3 && (g.getLsbD 4 && (g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 22 && true)))))) || ((!g.getLsbD 0) && ((!g.getLsbD 3) && ((!g.getLsbD 4) && ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 22) && true)))))));
  let h53 : Bool := ((g.getLsbD 1 && (g.getLsbD 3 && (g.getLsbD 4 && (g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 22 && true)))))) || ((!g.getLsbD 1) && ((!g.getLsbD 3) && ((!g.getLsbD 4) && ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 22) && true)))))));
  let h57 : Bool := ((g.getLsbD 2 && (g.getLsbD 3 && (g.getLsbD 4 && (g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 22 && true)))))) || ((!g.getLsbD 2) && ((!g.getLsbD 3) && ((!g.getLsbD 4) && ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 22) && true)))))));
  let h65 : Bool := ((g.getLsbD 5 && true) || ((!g.getLsbD 5) && true));
  let h66 : Bool := ((g.getLsbD 11 && true) || ((!g.getLsbD 11) && true));
  let h68 : Bool := ((g.getLsbD 16 && true) || ((!g.getLsbD 16) && true));
  let h70 : Bool := ((g.getLsbD 7 && (g.getLsbD 11 && (g.getLsbD 16 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 11) && ((!g.getLsbD 16) && true))));
  let h72 : Bool := ((g.getLsbD 20 && true) || ((!g.getLsbD 20) && true));
  let h74 : Bool := ((g.getLsbD 8 && (g.getLsbD 11 && (g.getLsbD 20 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 11) && ((!g.getLsbD 20) && true))));
  let h76 : Bool := ((g.getLsbD 13 && (g.getLsbD 16 && (g.getLsbD 20 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 16) && ((!g.getLsbD 20) && true))));
  let h130 : Bool := ((g.getLsbD 12 && true) || ((!g.getLsbD 12) && true));
  let h132 : Bool := ((g.getLsbD 17 && true) || ((!g.getLsbD 17) && true));
  let h134 : Bool := ((g.getLsbD 7 && (g.getLsbD 12 && (g.getLsbD 17 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 12) && ((!g.getLsbD 17) && true))));
  let h136 : Bool := ((g.getLsbD 21 && true) || ((!g.getLsbD 21) && true));
  let h138 : Bool := ((g.getLsbD 8 && (g.getLsbD 12 && (g.getLsbD 21 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 12) && ((!g.getLsbD 21) && true))));
  let h184 : Bool := ((g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 21 && (g.getLsbD 22 && (g.getLsbD 24 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 21) && ((!g.getLsbD 22) && ((!g.getLsbD 24) && ((!g.getLsbD 26) && true)))))));
  let h192 : Bool := ((g.getLsbD 27 && true) || ((!g.getLsbD 27) && true));
  let h194 : Bool := ((g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 27 && true))) || ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 27) && true))));
  (((h49 && h70) && h136) || (((h49 && h74) && h132) || (((h49 && h130) && h76) || (((h49 && h134) && h72) || (((h49 && h138) && h68) || (((h49 && h194) && h12) || (((h51 && h12) && h192) || (((h51 && h68) && h136) || (((h51 && h132) && h72) || (((h53 && h10) && h192) || (((h53 && h66) && h136) || (((h53 && h130) && h72) || (((h57 && h6) && h192) || (((h57 && h66) && h132) || (((h57 && h130) && h68) || (((h65 && h6) && h184) || false))))))))))))))))

theorem eightBlock15_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock15.any (testCover8 g)=expandedEightBlock15 g := by
  rfl

def expandedEightBlock16 (g : BitVec 28) : Bool :=
  let h10 : Bool := ((g.getLsbD 8 && true) || ((!g.getLsbD 8) && true));
  let h14 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 13 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 13) && true))));
  let h18 : Bool := ((g.getLsbD 9 && true) || ((!g.getLsbD 9) && true));
  let h22 : Bool := ((g.getLsbD 7 && (g.getLsbD 9 && (g.getLsbD 14 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 9) && ((!g.getLsbD 14) && true))));
  let h26 : Bool := ((g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 18 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 18) && true))));
  let h30 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 13 && (g.getLsbD 14 && (g.getLsbD 18 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 13) && ((!g.getLsbD 14) && ((!g.getLsbD 18) && true)))))));
  let h34 : Bool := ((g.getLsbD 10 && true) || ((!g.getLsbD 10) && true));
  let h38 : Bool := ((g.getLsbD 7 && (g.getLsbD 10 && (g.getLsbD 15 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 10) && ((!g.getLsbD 15) && true))));
  let h42 : Bool := ((g.getLsbD 8 && (g.getLsbD 10 && (g.getLsbD 19 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 10) && ((!g.getLsbD 19) && true))));
  let h46 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 10 && (g.getLsbD 13 && (g.getLsbD 15 && (g.getLsbD 19 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 10) && ((!g.getLsbD 13) && ((!g.getLsbD 15) && ((!g.getLsbD 19) && true)))))));
  let h50 : Bool := ((g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 22 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 22) && true))));
  let h52 : Bool := ((g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 22 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 22) && true))));
  let h54 : Bool := ((g.getLsbD 7 && (g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 22 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 22) && true)))))));
  let h56 : Bool := ((g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 22 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 22) && true))));
  let h58 : Bool := ((g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 22 && true)))))) || ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 22) && true)))))));
  let h60 : Bool := ((g.getLsbD 13 && (g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 22 && true)))))) || ((!g.getLsbD 13) && ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 22) && true)))))));
  let h65 : Bool := ((g.getLsbD 5 && true) || ((!g.getLsbD 5) && true));
  let h130 : Bool := ((g.getLsbD 12 && true) || ((!g.getLsbD 12) && true));
  let h132 : Bool := ((g.getLsbD 17 && true) || ((!g.getLsbD 17) && true));
  let h134 : Bool := ((g.getLsbD 7 && (g.getLsbD 12 && (g.getLsbD 17 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 12) && ((!g.getLsbD 17) && true))));
  let h136 : Bool := ((g.getLsbD 21 && true) || ((!g.getLsbD 21) && true));
  let h138 : Bool := ((g.getLsbD 8 && (g.getLsbD 12 && (g.getLsbD 21 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 12) && ((!g.getLsbD 21) && true))));
  let h140 : Bool := ((g.getLsbD 13 && (g.getLsbD 17 && (g.getLsbD 21 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 17) && ((!g.getLsbD 21) && true))));
  let h144 : Bool := ((g.getLsbD 24 && true) || ((!g.getLsbD 24) && true));
  let h148 : Bool := ((g.getLsbD 14 && (g.getLsbD 17 && (g.getLsbD 24 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 17) && ((!g.getLsbD 24) && true))));
  let h152 : Bool := ((g.getLsbD 18 && (g.getLsbD 21 && (g.getLsbD 24 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 21) && ((!g.getLsbD 24) && true))));
  let h156 : Bool := ((g.getLsbD 13 && (g.getLsbD 14 && (g.getLsbD 17 && (g.getLsbD 18 && (g.getLsbD 21 && (g.getLsbD 24 && true)))))) || ((!g.getLsbD 13) && ((!g.getLsbD 14) && ((!g.getLsbD 17) && ((!g.getLsbD 18) && ((!g.getLsbD 21) && ((!g.getLsbD 24) && true)))))));
  let h160 : Bool := ((g.getLsbD 26 && true) || ((!g.getLsbD 26) && true));
  let h164 : Bool := ((g.getLsbD 15 && (g.getLsbD 17 && (g.getLsbD 26 && true))) || ((!g.getLsbD 15) && ((!g.getLsbD 17) && ((!g.getLsbD 26) && true))));
  let h168 : Bool := ((g.getLsbD 19 && (g.getLsbD 21 && (g.getLsbD 26 && true))) || ((!g.getLsbD 19) && ((!g.getLsbD 21) && ((!g.getLsbD 26) && true))));
  let h172 : Bool := ((g.getLsbD 13 && (g.getLsbD 15 && (g.getLsbD 17 && (g.getLsbD 19 && (g.getLsbD 21 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 13) && ((!g.getLsbD 15) && ((!g.getLsbD 17) && ((!g.getLsbD 19) && ((!g.getLsbD 21) && ((!g.getLsbD 26) && true)))))));
  let h176 : Bool := ((g.getLsbD 22 && (g.getLsbD 24 && (g.getLsbD 26 && true))) || ((!g.getLsbD 22) && ((!g.getLsbD 24) && ((!g.getLsbD 26) && true))));
  let h180 : Bool := ((g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 17 && (g.getLsbD 22 && (g.getLsbD 24 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 17) && ((!g.getLsbD 22) && ((!g.getLsbD 24) && ((!g.getLsbD 26) && true)))))));
  (((h65 && h10) && h180) || (((h65 && h14) && h176) || (((h65 && h18) && h172) || (((h65 && h22) && h168) || (((h65 && h26) && h164) || (((h65 && h30) && h160) || (((h65 && h34) && h156) || (((h65 && h38) && h152) || (((h65 && h42) && h148) || (((h65 && h46) && h144) || (((h65 && h50) && h140) || (((h65 && h54) && h136) || (((h65 && h58) && h132) || (((h65 && h130) && h60) || (((h65 && h134) && h56) || (((h65 && h138) && h52) || false))))))))))))))))

theorem eightBlock16_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock16.any (testCover8 g)=expandedEightBlock16 g := by
  rfl

def expandedEightBlock17 (g : BitVec 28) : Bool :=
  let h12 : Bool := ((g.getLsbD 13 && true) || ((!g.getLsbD 13) && true));
  let h20 : Bool := ((g.getLsbD 14 && true) || ((!g.getLsbD 14) && true));
  let h24 : Bool := ((g.getLsbD 18 && true) || ((!g.getLsbD 18) && true));
  let h28 : Bool := ((g.getLsbD 13 && (g.getLsbD 14 && (g.getLsbD 18 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 14) && ((!g.getLsbD 18) && true))));
  let h36 : Bool := ((g.getLsbD 15 && true) || ((!g.getLsbD 15) && true));
  let h40 : Bool := ((g.getLsbD 19 && true) || ((!g.getLsbD 19) && true));
  let h44 : Bool := ((g.getLsbD 13 && (g.getLsbD 15 && (g.getLsbD 19 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 15) && ((!g.getLsbD 19) && true))));
  let h48 : Bool := ((g.getLsbD 22 && true) || ((!g.getLsbD 22) && true));
  let h52 : Bool := ((g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 22 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 22) && true))));
  let h56 : Bool := ((g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 22 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 22) && true))));
  let h65 : Bool := ((g.getLsbD 5 && true) || ((!g.getLsbD 5) && true));
  let h67 : Bool := ((g.getLsbD 0 && (g.getLsbD 5 && (g.getLsbD 11 && true))) || ((!g.getLsbD 0) && ((!g.getLsbD 5) && ((!g.getLsbD 11) && true))));
  let h132 : Bool := ((g.getLsbD 17 && true) || ((!g.getLsbD 17) && true));
  let h136 : Bool := ((g.getLsbD 21 && true) || ((!g.getLsbD 21) && true));
  let h140 : Bool := ((g.getLsbD 13 && (g.getLsbD 17 && (g.getLsbD 21 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 17) && ((!g.getLsbD 21) && true))));
  let h142 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 12 && (g.getLsbD 13 && (g.getLsbD 17 && (g.getLsbD 21 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 12) && ((!g.getLsbD 13) && ((!g.getLsbD 17) && ((!g.getLsbD 21) && true)))))));
  let h144 : Bool := ((g.getLsbD 24 && true) || ((!g.getLsbD 24) && true));
  let h146 : Bool := ((g.getLsbD 9 && (g.getLsbD 12 && (g.getLsbD 24 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 12) && ((!g.getLsbD 24) && true))));
  let h150 : Bool := ((g.getLsbD 7 && (g.getLsbD 9 && (g.getLsbD 12 && (g.getLsbD 14 && (g.getLsbD 17 && (g.getLsbD 24 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 9) && ((!g.getLsbD 12) && ((!g.getLsbD 14) && ((!g.getLsbD 17) && ((!g.getLsbD 24) && true)))))));
  let h152 : Bool := ((g.getLsbD 18 && (g.getLsbD 21 && (g.getLsbD 24 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 21) && ((!g.getLsbD 24) && true))));
  let h154 : Bool := ((g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 12 && (g.getLsbD 18 && (g.getLsbD 21 && (g.getLsbD 24 && true)))))) || ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 12) && ((!g.getLsbD 18) && ((!g.getLsbD 21) && ((!g.getLsbD 24) && true)))))));
  let h160 : Bool := ((g.getLsbD 26 && true) || ((!g.getLsbD 26) && true));
  let h162 : Bool := ((g.getLsbD 10 && (g.getLsbD 12 && (g.getLsbD 26 && true))) || ((!g.getLsbD 10) && ((!g.getLsbD 12) && ((!g.getLsbD 26) && true))));
  let h166 : Bool := ((g.getLsbD 7 && (g.getLsbD 10 && (g.getLsbD 12 && (g.getLsbD 15 && (g.getLsbD 17 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 10) && ((!g.getLsbD 12) && ((!g.getLsbD 15) && ((!g.getLsbD 17) && ((!g.getLsbD 26) && true)))))));
  let h168 : Bool := ((g.getLsbD 19 && (g.getLsbD 21 && (g.getLsbD 26 && true))) || ((!g.getLsbD 19) && ((!g.getLsbD 21) && ((!g.getLsbD 26) && true))));
  let h170 : Bool := ((g.getLsbD 8 && (g.getLsbD 10 && (g.getLsbD 12 && (g.getLsbD 19 && (g.getLsbD 21 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 8) && ((!g.getLsbD 10) && ((!g.getLsbD 12) && ((!g.getLsbD 19) && ((!g.getLsbD 21) && ((!g.getLsbD 26) && true)))))));
  let h176 : Bool := ((g.getLsbD 22 && (g.getLsbD 24 && (g.getLsbD 26 && true))) || ((!g.getLsbD 22) && ((!g.getLsbD 24) && ((!g.getLsbD 26) && true))));
  let h178 : Bool := ((g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 12 && (g.getLsbD 22 && (g.getLsbD 24 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 12) && ((!g.getLsbD 22) && ((!g.getLsbD 24) && ((!g.getLsbD 26) && true)))))));
  (((h65 && h142) && h48) || (((h65 && h146) && h44) || (((h65 && h150) && h40) || (((h65 && h154) && h36) || (((h65 && h162) && h28) || (((h65 && h166) && h24) || (((h65 && h170) && h20) || (((h65 && h178) && h12) || (((h67 && h12) && h176) || (((h67 && h20) && h168) || (((h67 && h28) && h160) || (((h67 && h36) && h152) || (((h67 && h44) && h144) || (((h67 && h52) && h136) || (((h67 && h132) && h56) || (((h67 && h140) && h48) || false))))))))))))))))

theorem eightBlock17_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock17.any (testCover8 g)=expandedEightBlock17 g := by
  rfl

def expandedEightBlock18 (g : BitVec 28) : Bool :=
  let h6 : Bool := ((g.getLsbD 7 && true) || ((!g.getLsbD 7) && true));
  let h10 : Bool := ((g.getLsbD 8 && true) || ((!g.getLsbD 8) && true));
  let h18 : Bool := ((g.getLsbD 9 && true) || ((!g.getLsbD 9) && true));
  let h24 : Bool := ((g.getLsbD 18 && true) || ((!g.getLsbD 18) && true));
  let h26 : Bool := ((g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 18 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 18) && true))));
  let h34 : Bool := ((g.getLsbD 10 && true) || ((!g.getLsbD 10) && true));
  let h40 : Bool := ((g.getLsbD 19 && true) || ((!g.getLsbD 19) && true));
  let h42 : Bool := ((g.getLsbD 8 && (g.getLsbD 10 && (g.getLsbD 19 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 10) && ((!g.getLsbD 19) && true))));
  let h48 : Bool := ((g.getLsbD 22 && true) || ((!g.getLsbD 22) && true));
  let h50 : Bool := ((g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 22 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 22) && true))));
  let h56 : Bool := ((g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 22 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 22) && true))));
  let h67 : Bool := ((g.getLsbD 0 && (g.getLsbD 5 && (g.getLsbD 11 && true))) || ((!g.getLsbD 0) && ((!g.getLsbD 5) && ((!g.getLsbD 11) && true))));
  let h69 : Bool := ((g.getLsbD 1 && (g.getLsbD 5 && (g.getLsbD 16 && true))) || ((!g.getLsbD 1) && ((!g.getLsbD 5) && ((!g.getLsbD 16) && true))));
  let h71 : Bool := ((g.getLsbD 0 && (g.getLsbD 1 && (g.getLsbD 5 && (g.getLsbD 7 && (g.getLsbD 11 && (g.getLsbD 16 && true)))))) || ((!g.getLsbD 0) && ((!g.getLsbD 1) && ((!g.getLsbD 5) && ((!g.getLsbD 7) && ((!g.getLsbD 11) && ((!g.getLsbD 16) && true)))))));
  let h73 : Bool := ((g.getLsbD 2 && (g.getLsbD 5 && (g.getLsbD 20 && true))) || ((!g.getLsbD 2) && ((!g.getLsbD 5) && ((!g.getLsbD 20) && true))));
  let h130 : Bool := ((g.getLsbD 12 && true) || ((!g.getLsbD 12) && true));
  let h136 : Bool := ((g.getLsbD 21 && true) || ((!g.getLsbD 21) && true));
  let h138 : Bool := ((g.getLsbD 8 && (g.getLsbD 12 && (g.getLsbD 21 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 12) && ((!g.getLsbD 21) && true))));
  let h144 : Bool := ((g.getLsbD 24 && true) || ((!g.getLsbD 24) && true));
  let h146 : Bool := ((g.getLsbD 9 && (g.getLsbD 12 && (g.getLsbD 24 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 12) && ((!g.getLsbD 24) && true))));
  let h148 : Bool := ((g.getLsbD 14 && (g.getLsbD 17 && (g.getLsbD 24 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 17) && ((!g.getLsbD 24) && true))));
  let h152 : Bool := ((g.getLsbD 18 && (g.getLsbD 21 && (g.getLsbD 24 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 21) && ((!g.getLsbD 24) && true))));
  let h160 : Bool := ((g.getLsbD 26 && true) || ((!g.getLsbD 26) && true));
  let h162 : Bool := ((g.getLsbD 10 && (g.getLsbD 12 && (g.getLsbD 26 && true))) || ((!g.getLsbD 10) && ((!g.getLsbD 12) && ((!g.getLsbD 26) && true))));
  let h164 : Bool := ((g.getLsbD 15 && (g.getLsbD 17 && (g.getLsbD 26 && true))) || ((!g.getLsbD 15) && ((!g.getLsbD 17) && ((!g.getLsbD 26) && true))));
  let h168 : Bool := ((g.getLsbD 19 && (g.getLsbD 21 && (g.getLsbD 26 && true))) || ((!g.getLsbD 19) && ((!g.getLsbD 21) && ((!g.getLsbD 26) && true))));
  let h176 : Bool := ((g.getLsbD 22 && (g.getLsbD 24 && (g.getLsbD 26 && true))) || ((!g.getLsbD 22) && ((!g.getLsbD 24) && ((!g.getLsbD 26) && true))));
  (((h67 && h148) && h40) || (((h67 && h164) && h24) || (((h69 && h10) && h176) || (((h69 && h18) && h168) || (((h69 && h26) && h160) || (((h69 && h34) && h152) || (((h69 && h42) && h144) || (((h69 && h50) && h136) || (((h69 && h130) && h56) || (((h69 && h138) && h48) || (((h69 && h146) && h40) || (((h69 && h162) && h24) || (((h71 && h24) && h160) || (((h71 && h40) && h144) || (((h71 && h136) && h48) || (((h73 && h6) && h176) || false))))))))))))))))

theorem eightBlock18_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock18.any (testCover8 g)=expandedEightBlock18 g := by
  rfl

def expandedEightBlock19 (g : BitVec 28) : Bool :=
  let h6 : Bool := ((g.getLsbD 7 && true) || ((!g.getLsbD 7) && true));
  let h18 : Bool := ((g.getLsbD 9 && true) || ((!g.getLsbD 9) && true));
  let h20 : Bool := ((g.getLsbD 14 && true) || ((!g.getLsbD 14) && true));
  let h22 : Bool := ((g.getLsbD 7 && (g.getLsbD 9 && (g.getLsbD 14 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 9) && ((!g.getLsbD 14) && true))));
  let h34 : Bool := ((g.getLsbD 10 && true) || ((!g.getLsbD 10) && true));
  let h36 : Bool := ((g.getLsbD 15 && true) || ((!g.getLsbD 15) && true));
  let h38 : Bool := ((g.getLsbD 7 && (g.getLsbD 10 && (g.getLsbD 15 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 10) && ((!g.getLsbD 15) && true))));
  let h48 : Bool := ((g.getLsbD 22 && true) || ((!g.getLsbD 22) && true));
  let h50 : Bool := ((g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 22 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 22) && true))));
  let h52 : Bool := ((g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 22 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 22) && true))));
  let h73 : Bool := ((g.getLsbD 2 && (g.getLsbD 5 && (g.getLsbD 20 && true))) || ((!g.getLsbD 2) && ((!g.getLsbD 5) && ((!g.getLsbD 20) && true))));
  let h75 : Bool := ((g.getLsbD 0 && (g.getLsbD 2 && (g.getLsbD 5 && (g.getLsbD 8 && (g.getLsbD 11 && (g.getLsbD 20 && true)))))) || ((!g.getLsbD 0) && ((!g.getLsbD 2) && ((!g.getLsbD 5) && ((!g.getLsbD 8) && ((!g.getLsbD 11) && ((!g.getLsbD 20) && true)))))));
  let h77 : Bool := ((g.getLsbD 1 && (g.getLsbD 2 && (g.getLsbD 5 && (g.getLsbD 13 && (g.getLsbD 16 && (g.getLsbD 20 && true)))))) || ((!g.getLsbD 1) && ((!g.getLsbD 2) && ((!g.getLsbD 5) && ((!g.getLsbD 13) && ((!g.getLsbD 16) && ((!g.getLsbD 20) && true)))))));
  let h81 : Bool := ((g.getLsbD 3 && (g.getLsbD 5 && (g.getLsbD 23 && true))) || ((!g.getLsbD 3) && ((!g.getLsbD 5) && ((!g.getLsbD 23) && true))));
  let h130 : Bool := ((g.getLsbD 12 && true) || ((!g.getLsbD 12) && true));
  let h132 : Bool := ((g.getLsbD 17 && true) || ((!g.getLsbD 17) && true));
  let h134 : Bool := ((g.getLsbD 7 && (g.getLsbD 12 && (g.getLsbD 17 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 12) && ((!g.getLsbD 17) && true))));
  let h144 : Bool := ((g.getLsbD 24 && true) || ((!g.getLsbD 24) && true));
  let h146 : Bool := ((g.getLsbD 9 && (g.getLsbD 12 && (g.getLsbD 24 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 12) && ((!g.getLsbD 24) && true))));
  let h148 : Bool := ((g.getLsbD 14 && (g.getLsbD 17 && (g.getLsbD 24 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 17) && ((!g.getLsbD 24) && true))));
  let h160 : Bool := ((g.getLsbD 26 && true) || ((!g.getLsbD 26) && true));
  let h162 : Bool := ((g.getLsbD 10 && (g.getLsbD 12 && (g.getLsbD 26 && true))) || ((!g.getLsbD 10) && ((!g.getLsbD 12) && ((!g.getLsbD 26) && true))));
  let h164 : Bool := ((g.getLsbD 15 && (g.getLsbD 17 && (g.getLsbD 26 && true))) || ((!g.getLsbD 15) && ((!g.getLsbD 17) && ((!g.getLsbD 26) && true))));
  let h168 : Bool := ((g.getLsbD 19 && (g.getLsbD 21 && (g.getLsbD 26 && true))) || ((!g.getLsbD 19) && ((!g.getLsbD 21) && ((!g.getLsbD 26) && true))));
  (((h73 && h18) && h164) || (((h73 && h22) && h160) || (((h73 && h34) && h148) || (((h73 && h38) && h144) || (((h73 && h50) && h132) || (((h73 && h130) && h52) || (((h73 && h134) && h48) || (((h73 && h146) && h36) || (((h73 && h162) && h20) || (((h75 && h20) && h160) || (((h75 && h36) && h144) || (((h75 && h132) && h48) || (((h77 && h18) && h160) || (((h77 && h34) && h144) || (((h77 && h130) && h48) || (((h81 && h6) && h168) || false))))))))))))))))

theorem eightBlock19_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock19.any (testCover8 g)=expandedEightBlock19 g := by
  rfl

def expandedEightBlock20 (g : BitVec 28) : Bool :=
  let h6 : Bool := ((g.getLsbD 7 && true) || ((!g.getLsbD 7) && true));
  let h10 : Bool := ((g.getLsbD 8 && true) || ((!g.getLsbD 8) && true));
  let h12 : Bool := ((g.getLsbD 13 && true) || ((!g.getLsbD 13) && true));
  let h14 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 13 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 13) && true))));
  let h34 : Bool := ((g.getLsbD 10 && true) || ((!g.getLsbD 10) && true));
  let h36 : Bool := ((g.getLsbD 15 && true) || ((!g.getLsbD 15) && true));
  let h38 : Bool := ((g.getLsbD 7 && (g.getLsbD 10 && (g.getLsbD 15 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 10) && ((!g.getLsbD 15) && true))));
  let h40 : Bool := ((g.getLsbD 19 && true) || ((!g.getLsbD 19) && true));
  let h42 : Bool := ((g.getLsbD 8 && (g.getLsbD 10 && (g.getLsbD 19 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 10) && ((!g.getLsbD 19) && true))));
  let h44 : Bool := ((g.getLsbD 13 && (g.getLsbD 15 && (g.getLsbD 19 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 15) && ((!g.getLsbD 19) && true))));
  let h81 : Bool := ((g.getLsbD 3 && (g.getLsbD 5 && (g.getLsbD 23 && true))) || ((!g.getLsbD 3) && ((!g.getLsbD 5) && ((!g.getLsbD 23) && true))));
  let h83 : Bool := ((g.getLsbD 0 && (g.getLsbD 3 && (g.getLsbD 5 && (g.getLsbD 9 && (g.getLsbD 11 && (g.getLsbD 23 && true)))))) || ((!g.getLsbD 0) && ((!g.getLsbD 3) && ((!g.getLsbD 5) && ((!g.getLsbD 9) && ((!g.getLsbD 11) && ((!g.getLsbD 23) && true)))))));
  let h85 : Bool := ((g.getLsbD 1 && (g.getLsbD 3 && (g.getLsbD 5 && (g.getLsbD 14 && (g.getLsbD 16 && (g.getLsbD 23 && true)))))) || ((!g.getLsbD 1) && ((!g.getLsbD 3) && ((!g.getLsbD 5) && ((!g.getLsbD 14) && ((!g.getLsbD 16) && ((!g.getLsbD 23) && true)))))));
  let h89 : Bool := ((g.getLsbD 2 && (g.getLsbD 3 && (g.getLsbD 5 && (g.getLsbD 18 && (g.getLsbD 20 && (g.getLsbD 23 && true)))))) || ((!g.getLsbD 2) && ((!g.getLsbD 3) && ((!g.getLsbD 5) && ((!g.getLsbD 18) && ((!g.getLsbD 20) && ((!g.getLsbD 23) && true)))))));
  let h130 : Bool := ((g.getLsbD 12 && true) || ((!g.getLsbD 12) && true));
  let h132 : Bool := ((g.getLsbD 17 && true) || ((!g.getLsbD 17) && true));
  let h134 : Bool := ((g.getLsbD 7 && (g.getLsbD 12 && (g.getLsbD 17 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 12) && ((!g.getLsbD 17) && true))));
  let h136 : Bool := ((g.getLsbD 21 && true) || ((!g.getLsbD 21) && true));
  let h138 : Bool := ((g.getLsbD 8 && (g.getLsbD 12 && (g.getLsbD 21 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 12) && ((!g.getLsbD 21) && true))));
  let h140 : Bool := ((g.getLsbD 13 && (g.getLsbD 17 && (g.getLsbD 21 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 17) && ((!g.getLsbD 21) && true))));
  let h160 : Bool := ((g.getLsbD 26 && true) || ((!g.getLsbD 26) && true));
  let h162 : Bool := ((g.getLsbD 10 && (g.getLsbD 12 && (g.getLsbD 26 && true))) || ((!g.getLsbD 10) && ((!g.getLsbD 12) && ((!g.getLsbD 26) && true))));
  let h164 : Bool := ((g.getLsbD 15 && (g.getLsbD 17 && (g.getLsbD 26 && true))) || ((!g.getLsbD 15) && ((!g.getLsbD 17) && ((!g.getLsbD 26) && true))));
  (((h81 && h10) && h164) || (((h81 && h14) && h160) || (((h81 && h34) && h140) || (((h81 && h38) && h136) || (((h81 && h42) && h132) || (((h81 && h130) && h44) || (((h81 && h134) && h40) || (((h81 && h138) && h36) || (((h81 && h162) && h12) || (((h83 && h12) && h160) || (((h83 && h36) && h136) || (((h83 && h132) && h40) || (((h85 && h10) && h160) || (((h85 && h34) && h136) || (((h85 && h130) && h40) || (((h89 && h6) && h160) || false))))))))))))))))

theorem eightBlock20_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock20.any (testCover8 g)=expandedEightBlock20 g := by
  rfl

def expandedEightBlock21 (g : BitVec 28) : Bool :=
  let h6 : Bool := ((g.getLsbD 7 && true) || ((!g.getLsbD 7) && true));
  let h10 : Bool := ((g.getLsbD 8 && true) || ((!g.getLsbD 8) && true));
  let h12 : Bool := ((g.getLsbD 13 && true) || ((!g.getLsbD 13) && true));
  let h14 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 13 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 13) && true))));
  let h18 : Bool := ((g.getLsbD 9 && true) || ((!g.getLsbD 9) && true));
  let h20 : Bool := ((g.getLsbD 14 && true) || ((!g.getLsbD 14) && true));
  let h22 : Bool := ((g.getLsbD 7 && (g.getLsbD 9 && (g.getLsbD 14 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 9) && ((!g.getLsbD 14) && true))));
  let h24 : Bool := ((g.getLsbD 18 && true) || ((!g.getLsbD 18) && true));
  let h26 : Bool := ((g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 18 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 18) && true))));
  let h28 : Bool := ((g.getLsbD 13 && (g.getLsbD 14 && (g.getLsbD 18 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 14) && ((!g.getLsbD 18) && true))));
  let h34 : Bool := ((g.getLsbD 10 && true) || ((!g.getLsbD 10) && true));
  let h36 : Bool := ((g.getLsbD 15 && true) || ((!g.getLsbD 15) && true));
  let h89 : Bool := ((g.getLsbD 2 && (g.getLsbD 3 && (g.getLsbD 5 && (g.getLsbD 18 && (g.getLsbD 20 && (g.getLsbD 23 && true)))))) || ((!g.getLsbD 2) && ((!g.getLsbD 3) && ((!g.getLsbD 5) && ((!g.getLsbD 18) && ((!g.getLsbD 20) && ((!g.getLsbD 23) && true)))))));
  let h97 : Bool := ((g.getLsbD 4 && (g.getLsbD 5 && (g.getLsbD 25 && true))) || ((!g.getLsbD 4) && ((!g.getLsbD 5) && ((!g.getLsbD 25) && true))));
  let h99 : Bool := ((g.getLsbD 0 && (g.getLsbD 4 && (g.getLsbD 5 && (g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 0) && ((!g.getLsbD 4) && ((!g.getLsbD 5) && ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 25) && true)))))));
  let h101 : Bool := ((g.getLsbD 1 && (g.getLsbD 4 && (g.getLsbD 5 && (g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 1) && ((!g.getLsbD 4) && ((!g.getLsbD 5) && ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 25) && true)))))));
  let h130 : Bool := ((g.getLsbD 12 && true) || ((!g.getLsbD 12) && true));
  let h132 : Bool := ((g.getLsbD 17 && true) || ((!g.getLsbD 17) && true));
  let h134 : Bool := ((g.getLsbD 7 && (g.getLsbD 12 && (g.getLsbD 17 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 12) && ((!g.getLsbD 17) && true))));
  let h136 : Bool := ((g.getLsbD 21 && true) || ((!g.getLsbD 21) && true));
  let h138 : Bool := ((g.getLsbD 8 && (g.getLsbD 12 && (g.getLsbD 21 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 12) && ((!g.getLsbD 21) && true))));
  let h140 : Bool := ((g.getLsbD 13 && (g.getLsbD 17 && (g.getLsbD 21 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 17) && ((!g.getLsbD 21) && true))));
  let h144 : Bool := ((g.getLsbD 24 && true) || ((!g.getLsbD 24) && true));
  let h146 : Bool := ((g.getLsbD 9 && (g.getLsbD 12 && (g.getLsbD 24 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 12) && ((!g.getLsbD 24) && true))));
  let h148 : Bool := ((g.getLsbD 14 && (g.getLsbD 17 && (g.getLsbD 24 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 17) && ((!g.getLsbD 24) && true))));
  let h152 : Bool := ((g.getLsbD 18 && (g.getLsbD 21 && (g.getLsbD 24 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 21) && ((!g.getLsbD 24) && true))));
  (((h89 && h34) && h132) || (((h89 && h130) && h36) || (((h97 && h6) && h152) || (((h97 && h10) && h148) || (((h97 && h14) && h144) || (((h97 && h18) && h140) || (((h97 && h22) && h136) || (((h97 && h26) && h132) || (((h97 && h130) && h28) || (((h97 && h134) && h24) || (((h97 && h138) && h20) || (((h97 && h146) && h12) || (((h99 && h12) && h144) || (((h99 && h20) && h136) || (((h99 && h132) && h24) || (((h101 && h10) && h144) || false))))))))))))))))

theorem eightBlock21_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock21.any (testCover8 g)=expandedEightBlock21 g := by
  rfl

def expandedEightBlock22 (g : BitVec 28) : Bool :=
  let h6 : Bool := ((g.getLsbD 7 && true) || ((!g.getLsbD 7) && true));
  let h10 : Bool := ((g.getLsbD 8 && true) || ((!g.getLsbD 8) && true));
  let h12 : Bool := ((g.getLsbD 13 && true) || ((!g.getLsbD 13) && true));
  let h14 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 13 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 13) && true))));
  let h18 : Bool := ((g.getLsbD 9 && true) || ((!g.getLsbD 9) && true));
  let h20 : Bool := ((g.getLsbD 14 && true) || ((!g.getLsbD 14) && true));
  let h22 : Bool := ((g.getLsbD 7 && (g.getLsbD 9 && (g.getLsbD 14 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 9) && ((!g.getLsbD 14) && true))));
  let h24 : Bool := ((g.getLsbD 18 && true) || ((!g.getLsbD 18) && true));
  let h26 : Bool := ((g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 18 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 18) && true))));
  let h30 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 13 && (g.getLsbD 14 && (g.getLsbD 18 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 13) && ((!g.getLsbD 14) && ((!g.getLsbD 18) && true)))))));
  let h34 : Bool := ((g.getLsbD 10 && true) || ((!g.getLsbD 10) && true));
  let h92 : Bool := ((g.getLsbD 13 && (g.getLsbD 14 && (g.getLsbD 16 && (g.getLsbD 18 && (g.getLsbD 20 && (g.getLsbD 23 && true)))))) || ((!g.getLsbD 13) && ((!g.getLsbD 14) && ((!g.getLsbD 16) && ((!g.getLsbD 18) && ((!g.getLsbD 20) && ((!g.getLsbD 23) && true)))))));
  let h96 : Bool := ((g.getLsbD 25 && true) || ((!g.getLsbD 25) && true));
  let h100 : Bool := ((g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 25 && true))) || ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 25) && true))));
  let h101 : Bool := ((g.getLsbD 1 && (g.getLsbD 4 && (g.getLsbD 5 && (g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 1) && ((!g.getLsbD 4) && ((!g.getLsbD 5) && ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 25) && true)))))));
  let h104 : Bool := ((g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 25 && true))) || ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 25) && true))));
  let h105 : Bool := ((g.getLsbD 2 && (g.getLsbD 4 && (g.getLsbD 5 && (g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 2) && ((!g.getLsbD 4) && ((!g.getLsbD 5) && ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 25) && true)))))));
  let h108 : Bool := ((g.getLsbD 13 && (g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 13) && ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 25) && true)))))));
  let h112 : Bool := ((g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 25 && true))) || ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 25) && true))));
  let h113 : Bool := ((g.getLsbD 3 && (g.getLsbD 4 && (g.getLsbD 5 && (g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 3) && ((!g.getLsbD 4) && ((!g.getLsbD 5) && ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 25) && true)))))));
  let h116 : Bool := ((g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 25) && true)))))));
  let h120 : Bool := ((g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 25) && true)))))));
  let h129 : Bool := ((g.getLsbD 6 && true) || ((!g.getLsbD 6) && true));
  let h130 : Bool := ((g.getLsbD 12 && true) || ((!g.getLsbD 12) && true));
  let h132 : Bool := ((g.getLsbD 17 && true) || ((!g.getLsbD 17) && true));
  let h136 : Bool := ((g.getLsbD 21 && true) || ((!g.getLsbD 21) && true));
  let h144 : Bool := ((g.getLsbD 24 && true) || ((!g.getLsbD 24) && true));
  (((h101 && h18) && h136) || (((h101 && h130) && h24) || (((h105 && h6) && h144) || (((h105 && h18) && h132) || (((h105 && h130) && h20) || (((h113 && h6) && h136) || (((h113 && h10) && h132) || (((h113 && h130) && h12) || (((h129 && h6) && h120) || (((h129 && h10) && h116) || (((h129 && h14) && h112) || (((h129 && h18) && h108) || (((h129 && h22) && h104) || (((h129 && h26) && h100) || (((h129 && h30) && h96) || (((h129 && h34) && h92) || false))))))))))))))))

theorem eightBlock22_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock22.any (testCover8 g)=expandedEightBlock22 g := by
  rfl

def expandedEightBlock23 (g : BitVec 28) : Bool :=
  let h20 : Bool := ((g.getLsbD 14 && true) || ((!g.getLsbD 14) && true));
  let h24 : Bool := ((g.getLsbD 18 && true) || ((!g.getLsbD 18) && true));
  let h28 : Bool := ((g.getLsbD 13 && (g.getLsbD 14 && (g.getLsbD 18 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 14) && ((!g.getLsbD 18) && true))));
  let h36 : Bool := ((g.getLsbD 15 && true) || ((!g.getLsbD 15) && true));
  let h38 : Bool := ((g.getLsbD 7 && (g.getLsbD 10 && (g.getLsbD 15 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 10) && ((!g.getLsbD 15) && true))));
  let h40 : Bool := ((g.getLsbD 19 && true) || ((!g.getLsbD 19) && true));
  let h42 : Bool := ((g.getLsbD 8 && (g.getLsbD 10 && (g.getLsbD 19 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 10) && ((!g.getLsbD 19) && true))));
  let h44 : Bool := ((g.getLsbD 13 && (g.getLsbD 15 && (g.getLsbD 19 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 15) && ((!g.getLsbD 19) && true))));
  let h46 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 10 && (g.getLsbD 13 && (g.getLsbD 15 && (g.getLsbD 19 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 10) && ((!g.getLsbD 13) && ((!g.getLsbD 15) && ((!g.getLsbD 19) && true)))))));
  let h48 : Bool := ((g.getLsbD 22 && true) || ((!g.getLsbD 22) && true));
  let h50 : Bool := ((g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 22 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 22) && true))));
  let h52 : Bool := ((g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 22 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 22) && true))));
  let h54 : Bool := ((g.getLsbD 7 && (g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 22 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 22) && true)))))));
  let h56 : Bool := ((g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 22 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 22) && true))));
  let h58 : Bool := ((g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 22 && true)))))) || ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 22) && true)))))));
  let h60 : Bool := ((g.getLsbD 13 && (g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 22 && true)))))) || ((!g.getLsbD 13) && ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 22) && true)))))));
  let h66 : Bool := ((g.getLsbD 11 && true) || ((!g.getLsbD 11) && true));
  let h68 : Bool := ((g.getLsbD 16 && true) || ((!g.getLsbD 16) && true));
  let h70 : Bool := ((g.getLsbD 7 && (g.getLsbD 11 && (g.getLsbD 16 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 11) && ((!g.getLsbD 16) && true))));
  let h72 : Bool := ((g.getLsbD 20 && true) || ((!g.getLsbD 20) && true));
  let h74 : Bool := ((g.getLsbD 8 && (g.getLsbD 11 && (g.getLsbD 20 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 11) && ((!g.getLsbD 20) && true))));
  let h76 : Bool := ((g.getLsbD 13 && (g.getLsbD 16 && (g.getLsbD 20 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 16) && ((!g.getLsbD 20) && true))));
  let h78 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 11 && (g.getLsbD 13 && (g.getLsbD 16 && (g.getLsbD 20 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 11) && ((!g.getLsbD 13) && ((!g.getLsbD 16) && ((!g.getLsbD 20) && true)))))));
  let h80 : Bool := ((g.getLsbD 23 && true) || ((!g.getLsbD 23) && true));
  let h82 : Bool := ((g.getLsbD 9 && (g.getLsbD 11 && (g.getLsbD 23 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 11) && ((!g.getLsbD 23) && true))));
  let h84 : Bool := ((g.getLsbD 14 && (g.getLsbD 16 && (g.getLsbD 23 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 16) && ((!g.getLsbD 23) && true))));
  let h86 : Bool := ((g.getLsbD 7 && (g.getLsbD 9 && (g.getLsbD 11 && (g.getLsbD 14 && (g.getLsbD 16 && (g.getLsbD 23 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 9) && ((!g.getLsbD 11) && ((!g.getLsbD 14) && ((!g.getLsbD 16) && ((!g.getLsbD 23) && true)))))));
  let h88 : Bool := ((g.getLsbD 18 && (g.getLsbD 20 && (g.getLsbD 23 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 20) && ((!g.getLsbD 23) && true))));
  let h90 : Bool := ((g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 11 && (g.getLsbD 18 && (g.getLsbD 20 && (g.getLsbD 23 && true)))))) || ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 11) && ((!g.getLsbD 18) && ((!g.getLsbD 20) && ((!g.getLsbD 23) && true)))))));
  let h98 : Bool := ((g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 25 && true))) || ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 25) && true))));
  let h102 : Bool := ((g.getLsbD 7 && (g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 7) && ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 25) && true)))))));
  let h106 : Bool := ((g.getLsbD 8 && (g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 8) && ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 25) && true)))))));
  let h129 : Bool := ((g.getLsbD 6 && true) || ((!g.getLsbD 6) && true));
  (((h129 && h38) && h88) || (((h129 && h42) && h84) || (((h129 && h46) && h80) || (((h129 && h50) && h76) || (((h129 && h54) && h72) || (((h129 && h58) && h68) || (((h129 && h66) && h60) || (((h129 && h70) && h56) || (((h129 && h74) && h52) || (((h129 && h78) && h48) || (((h129 && h82) && h44) || (((h129 && h86) && h40) || (((h129 && h90) && h36) || (((h129 && h98) && h28) || (((h129 && h102) && h24) || (((h129 && h106) && h20) || false))))))))))))))))

theorem eightBlock23_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock23.any (testCover8 g)=expandedEightBlock23 g := by
  rfl

def expandedEightBlock24 (g : BitVec 28) : Bool :=
  let h10 : Bool := ((g.getLsbD 8 && true) || ((!g.getLsbD 8) && true));
  let h12 : Bool := ((g.getLsbD 13 && true) || ((!g.getLsbD 13) && true));
  let h18 : Bool := ((g.getLsbD 9 && true) || ((!g.getLsbD 9) && true));
  let h20 : Bool := ((g.getLsbD 14 && true) || ((!g.getLsbD 14) && true));
  let h24 : Bool := ((g.getLsbD 18 && true) || ((!g.getLsbD 18) && true));
  let h26 : Bool := ((g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 18 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 18) && true))));
  let h28 : Bool := ((g.getLsbD 13 && (g.getLsbD 14 && (g.getLsbD 18 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 14) && ((!g.getLsbD 18) && true))));
  let h34 : Bool := ((g.getLsbD 10 && true) || ((!g.getLsbD 10) && true));
  let h36 : Bool := ((g.getLsbD 15 && true) || ((!g.getLsbD 15) && true));
  let h40 : Bool := ((g.getLsbD 19 && true) || ((!g.getLsbD 19) && true));
  let h42 : Bool := ((g.getLsbD 8 && (g.getLsbD 10 && (g.getLsbD 19 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 10) && ((!g.getLsbD 19) && true))));
  let h44 : Bool := ((g.getLsbD 13 && (g.getLsbD 15 && (g.getLsbD 19 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 15) && ((!g.getLsbD 19) && true))));
  let h48 : Bool := ((g.getLsbD 22 && true) || ((!g.getLsbD 22) && true));
  let h52 : Bool := ((g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 22 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 22) && true))));
  let h56 : Bool := ((g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 22 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 22) && true))));
  let h68 : Bool := ((g.getLsbD 16 && true) || ((!g.getLsbD 16) && true));
  let h72 : Bool := ((g.getLsbD 20 && true) || ((!g.getLsbD 20) && true));
  let h76 : Bool := ((g.getLsbD 13 && (g.getLsbD 16 && (g.getLsbD 20 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 16) && ((!g.getLsbD 20) && true))));
  let h80 : Bool := ((g.getLsbD 23 && true) || ((!g.getLsbD 23) && true));
  let h84 : Bool := ((g.getLsbD 14 && (g.getLsbD 16 && (g.getLsbD 23 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 16) && ((!g.getLsbD 23) && true))));
  let h88 : Bool := ((g.getLsbD 18 && (g.getLsbD 20 && (g.getLsbD 23 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 20) && ((!g.getLsbD 23) && true))));
  let h96 : Bool := ((g.getLsbD 25 && true) || ((!g.getLsbD 25) && true));
  let h100 : Bool := ((g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 25 && true))) || ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 25) && true))));
  let h104 : Bool := ((g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 25 && true))) || ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 25) && true))));
  let h112 : Bool := ((g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 25 && true))) || ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 25) && true))));
  let h114 : Bool := ((g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 25 && true)))))) || ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 25) && true)))))));
  let h129 : Bool := ((g.getLsbD 6 && true) || ((!g.getLsbD 6) && true));
  let h131 : Bool := ((g.getLsbD 0 && (g.getLsbD 6 && (g.getLsbD 12 && true))) || ((!g.getLsbD 0) && ((!g.getLsbD 6) && ((!g.getLsbD 12) && true))));
  let h133 : Bool := ((g.getLsbD 1 && (g.getLsbD 6 && (g.getLsbD 17 && true))) || ((!g.getLsbD 1) && ((!g.getLsbD 6) && ((!g.getLsbD 17) && true))));
  (((h129 && h114) && h12) || (((h131 && h12) && h112) || (((h131 && h20) && h104) || (((h131 && h28) && h96) || (((h131 && h36) && h88) || (((h131 && h44) && h80) || (((h131 && h52) && h72) || (((h131 && h68) && h56) || (((h131 && h76) && h48) || (((h131 && h84) && h40) || (((h131 && h100) && h24) || (((h133 && h10) && h112) || (((h133 && h18) && h104) || (((h133 && h26) && h96) || (((h133 && h34) && h88) || (((h133 && h42) && h80) || false))))))))))))))))

theorem eightBlock24_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock24.any (testCover8 g)=expandedEightBlock24 g := by
  rfl

def expandedEightBlock25 (g : BitVec 28) : Bool :=
  let h6 : Bool := ((g.getLsbD 7 && true) || ((!g.getLsbD 7) && true));
  let h18 : Bool := ((g.getLsbD 9 && true) || ((!g.getLsbD 9) && true));
  let h22 : Bool := ((g.getLsbD 7 && (g.getLsbD 9 && (g.getLsbD 14 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 9) && ((!g.getLsbD 14) && true))));
  let h24 : Bool := ((g.getLsbD 18 && true) || ((!g.getLsbD 18) && true));
  let h34 : Bool := ((g.getLsbD 10 && true) || ((!g.getLsbD 10) && true));
  let h38 : Bool := ((g.getLsbD 7 && (g.getLsbD 10 && (g.getLsbD 15 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 10) && ((!g.getLsbD 15) && true))));
  let h40 : Bool := ((g.getLsbD 19 && true) || ((!g.getLsbD 19) && true));
  let h48 : Bool := ((g.getLsbD 22 && true) || ((!g.getLsbD 22) && true));
  let h50 : Bool := ((g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 22 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 22) && true))));
  let h52 : Bool := ((g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 22 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 22) && true))));
  let h56 : Bool := ((g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 22 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 22) && true))));
  let h66 : Bool := ((g.getLsbD 11 && true) || ((!g.getLsbD 11) && true));
  let h68 : Bool := ((g.getLsbD 16 && true) || ((!g.getLsbD 16) && true));
  let h70 : Bool := ((g.getLsbD 7 && (g.getLsbD 11 && (g.getLsbD 16 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 11) && ((!g.getLsbD 16) && true))));
  let h72 : Bool := ((g.getLsbD 20 && true) || ((!g.getLsbD 20) && true));
  let h74 : Bool := ((g.getLsbD 8 && (g.getLsbD 11 && (g.getLsbD 20 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 11) && ((!g.getLsbD 20) && true))));
  let h80 : Bool := ((g.getLsbD 23 && true) || ((!g.getLsbD 23) && true));
  let h82 : Bool := ((g.getLsbD 9 && (g.getLsbD 11 && (g.getLsbD 23 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 11) && ((!g.getLsbD 23) && true))));
  let h84 : Bool := ((g.getLsbD 14 && (g.getLsbD 16 && (g.getLsbD 23 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 16) && ((!g.getLsbD 23) && true))));
  let h96 : Bool := ((g.getLsbD 25 && true) || ((!g.getLsbD 25) && true));
  let h98 : Bool := ((g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 25 && true))) || ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 25) && true))));
  let h100 : Bool := ((g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 25 && true))) || ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 25) && true))));
  let h112 : Bool := ((g.getLsbD 22 && (g.getLsbD 23 && (g.getLsbD 25 && true))) || ((!g.getLsbD 22) && ((!g.getLsbD 23) && ((!g.getLsbD 25) && true))));
  let h133 : Bool := ((g.getLsbD 1 && (g.getLsbD 6 && (g.getLsbD 17 && true))) || ((!g.getLsbD 1) && ((!g.getLsbD 6) && ((!g.getLsbD 17) && true))));
  let h135 : Bool := ((g.getLsbD 0 && (g.getLsbD 1 && (g.getLsbD 6 && (g.getLsbD 7 && (g.getLsbD 12 && (g.getLsbD 17 && true)))))) || ((!g.getLsbD 0) && ((!g.getLsbD 1) && ((!g.getLsbD 6) && ((!g.getLsbD 7) && ((!g.getLsbD 12) && ((!g.getLsbD 17) && true)))))));
  let h137 : Bool := ((g.getLsbD 2 && (g.getLsbD 6 && (g.getLsbD 21 && true))) || ((!g.getLsbD 2) && ((!g.getLsbD 6) && ((!g.getLsbD 21) && true))));
  (((h133 && h50) && h72) || (((h133 && h66) && h56) || (((h133 && h74) && h48) || (((h133 && h82) && h40) || (((h133 && h98) && h24) || (((h135 && h24) && h96) || (((h135 && h40) && h80) || (((h135 && h72) && h48) || (((h137 && h6) && h112) || (((h137 && h18) && h100) || (((h137 && h22) && h96) || (((h137 && h34) && h84) || (((h137 && h38) && h80) || (((h137 && h50) && h68) || (((h137 && h66) && h52) || (((h137 && h70) && h48) || false))))))))))))))))

theorem eightBlock25_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock25.any (testCover8 g)=expandedEightBlock25 g := by
  rfl

def expandedEightBlock26 (g : BitVec 28) : Bool :=
  let h6 : Bool := ((g.getLsbD 7 && true) || ((!g.getLsbD 7) && true));
  let h10 : Bool := ((g.getLsbD 8 && true) || ((!g.getLsbD 8) && true));
  let h14 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 13 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 13) && true))));
  let h18 : Bool := ((g.getLsbD 9 && true) || ((!g.getLsbD 9) && true));
  let h20 : Bool := ((g.getLsbD 14 && true) || ((!g.getLsbD 14) && true));
  let h34 : Bool := ((g.getLsbD 10 && true) || ((!g.getLsbD 10) && true));
  let h36 : Bool := ((g.getLsbD 15 && true) || ((!g.getLsbD 15) && true));
  let h38 : Bool := ((g.getLsbD 7 && (g.getLsbD 10 && (g.getLsbD 15 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 10) && ((!g.getLsbD 15) && true))));
  let h40 : Bool := ((g.getLsbD 19 && true) || ((!g.getLsbD 19) && true));
  let h42 : Bool := ((g.getLsbD 8 && (g.getLsbD 10 && (g.getLsbD 19 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 10) && ((!g.getLsbD 19) && true))));
  let h44 : Bool := ((g.getLsbD 13 && (g.getLsbD 15 && (g.getLsbD 19 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 15) && ((!g.getLsbD 19) && true))));
  let h48 : Bool := ((g.getLsbD 22 && true) || ((!g.getLsbD 22) && true));
  let h66 : Bool := ((g.getLsbD 11 && true) || ((!g.getLsbD 11) && true));
  let h68 : Bool := ((g.getLsbD 16 && true) || ((!g.getLsbD 16) && true));
  let h70 : Bool := ((g.getLsbD 7 && (g.getLsbD 11 && (g.getLsbD 16 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 11) && ((!g.getLsbD 16) && true))));
  let h72 : Bool := ((g.getLsbD 20 && true) || ((!g.getLsbD 20) && true));
  let h76 : Bool := ((g.getLsbD 13 && (g.getLsbD 16 && (g.getLsbD 20 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 16) && ((!g.getLsbD 20) && true))));
  let h80 : Bool := ((g.getLsbD 23 && true) || ((!g.getLsbD 23) && true));
  let h82 : Bool := ((g.getLsbD 9 && (g.getLsbD 11 && (g.getLsbD 23 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 11) && ((!g.getLsbD 23) && true))));
  let h96 : Bool := ((g.getLsbD 25 && true) || ((!g.getLsbD 25) && true));
  let h98 : Bool := ((g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 25 && true))) || ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 25) && true))));
  let h100 : Bool := ((g.getLsbD 15 && (g.getLsbD 16 && (g.getLsbD 25 && true))) || ((!g.getLsbD 15) && ((!g.getLsbD 16) && ((!g.getLsbD 25) && true))));
  let h104 : Bool := ((g.getLsbD 19 && (g.getLsbD 20 && (g.getLsbD 25 && true))) || ((!g.getLsbD 19) && ((!g.getLsbD 20) && ((!g.getLsbD 25) && true))));
  let h137 : Bool := ((g.getLsbD 2 && (g.getLsbD 6 && (g.getLsbD 21 && true))) || ((!g.getLsbD 2) && ((!g.getLsbD 6) && ((!g.getLsbD 21) && true))));
  let h139 : Bool := ((g.getLsbD 0 && (g.getLsbD 2 && (g.getLsbD 6 && (g.getLsbD 8 && (g.getLsbD 12 && (g.getLsbD 21 && true)))))) || ((!g.getLsbD 0) && ((!g.getLsbD 2) && ((!g.getLsbD 6) && ((!g.getLsbD 8) && ((!g.getLsbD 12) && ((!g.getLsbD 21) && true)))))));
  let h141 : Bool := ((g.getLsbD 1 && (g.getLsbD 2 && (g.getLsbD 6 && (g.getLsbD 13 && (g.getLsbD 17 && (g.getLsbD 21 && true)))))) || ((!g.getLsbD 1) && ((!g.getLsbD 2) && ((!g.getLsbD 6) && ((!g.getLsbD 13) && ((!g.getLsbD 17) && ((!g.getLsbD 21) && true)))))));
  let h145 : Bool := ((g.getLsbD 3 && (g.getLsbD 6 && (g.getLsbD 24 && true))) || ((!g.getLsbD 3) && ((!g.getLsbD 6) && ((!g.getLsbD 24) && true))));
  (((h137 && h82) && h36) || (((h137 && h98) && h20) || (((h139 && h20) && h96) || (((h139 && h36) && h80) || (((h139 && h68) && h48) || (((h141 && h18) && h96) || (((h141 && h34) && h80) || (((h141 && h66) && h48) || (((h145 && h6) && h104) || (((h145 && h10) && h100) || (((h145 && h14) && h96) || (((h145 && h34) && h76) || (((h145 && h38) && h72) || (((h145 && h42) && h68) || (((h145 && h66) && h44) || (((h145 && h70) && h40) || false))))))))))))))))

theorem eightBlock26_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock26.any (testCover8 g)=expandedEightBlock26 g := by
  rfl

def expandedEightBlock27 (g : BitVec 28) : Bool :=
  let h6 : Bool := ((g.getLsbD 7 && true) || ((!g.getLsbD 7) && true));
  let h10 : Bool := ((g.getLsbD 8 && true) || ((!g.getLsbD 8) && true));
  let h12 : Bool := ((g.getLsbD 13 && true) || ((!g.getLsbD 13) && true));
  let h14 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 13 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 13) && true))));
  let h18 : Bool := ((g.getLsbD 9 && true) || ((!g.getLsbD 9) && true));
  let h22 : Bool := ((g.getLsbD 7 && (g.getLsbD 9 && (g.getLsbD 14 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 9) && ((!g.getLsbD 14) && true))));
  let h34 : Bool := ((g.getLsbD 10 && true) || ((!g.getLsbD 10) && true));
  let h36 : Bool := ((g.getLsbD 15 && true) || ((!g.getLsbD 15) && true));
  let h40 : Bool := ((g.getLsbD 19 && true) || ((!g.getLsbD 19) && true));
  let h66 : Bool := ((g.getLsbD 11 && true) || ((!g.getLsbD 11) && true));
  let h68 : Bool := ((g.getLsbD 16 && true) || ((!g.getLsbD 16) && true));
  let h72 : Bool := ((g.getLsbD 20 && true) || ((!g.getLsbD 20) && true));
  let h74 : Bool := ((g.getLsbD 8 && (g.getLsbD 11 && (g.getLsbD 20 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 11) && ((!g.getLsbD 20) && true))));
  let h76 : Bool := ((g.getLsbD 13 && (g.getLsbD 16 && (g.getLsbD 20 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 16) && ((!g.getLsbD 20) && true))));
  let h80 : Bool := ((g.getLsbD 23 && true) || ((!g.getLsbD 23) && true));
  let h84 : Bool := ((g.getLsbD 14 && (g.getLsbD 16 && (g.getLsbD 23 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 16) && ((!g.getLsbD 23) && true))));
  let h88 : Bool := ((g.getLsbD 18 && (g.getLsbD 20 && (g.getLsbD 23 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 20) && ((!g.getLsbD 23) && true))));
  let h96 : Bool := ((g.getLsbD 25 && true) || ((!g.getLsbD 25) && true));
  let h98 : Bool := ((g.getLsbD 10 && (g.getLsbD 11 && (g.getLsbD 25 && true))) || ((!g.getLsbD 10) && ((!g.getLsbD 11) && ((!g.getLsbD 25) && true))));
  let h145 : Bool := ((g.getLsbD 3 && (g.getLsbD 6 && (g.getLsbD 24 && true))) || ((!g.getLsbD 3) && ((!g.getLsbD 6) && ((!g.getLsbD 24) && true))));
  let h147 : Bool := ((g.getLsbD 0 && (g.getLsbD 3 && (g.getLsbD 6 && (g.getLsbD 9 && (g.getLsbD 12 && (g.getLsbD 24 && true)))))) || ((!g.getLsbD 0) && ((!g.getLsbD 3) && ((!g.getLsbD 6) && ((!g.getLsbD 9) && ((!g.getLsbD 12) && ((!g.getLsbD 24) && true)))))));
  let h149 : Bool := ((g.getLsbD 1 && (g.getLsbD 3 && (g.getLsbD 6 && (g.getLsbD 14 && (g.getLsbD 17 && (g.getLsbD 24 && true)))))) || ((!g.getLsbD 1) && ((!g.getLsbD 3) && ((!g.getLsbD 6) && ((!g.getLsbD 14) && ((!g.getLsbD 17) && ((!g.getLsbD 24) && true)))))));
  let h153 : Bool := ((g.getLsbD 2 && (g.getLsbD 3 && (g.getLsbD 6 && (g.getLsbD 18 && (g.getLsbD 21 && (g.getLsbD 24 && true)))))) || ((!g.getLsbD 2) && ((!g.getLsbD 3) && ((!g.getLsbD 6) && ((!g.getLsbD 18) && ((!g.getLsbD 21) && ((!g.getLsbD 24) && true)))))));
  let h161 : Bool := ((g.getLsbD 4 && (g.getLsbD 6 && (g.getLsbD 26 && true))) || ((!g.getLsbD 4) && ((!g.getLsbD 6) && ((!g.getLsbD 26) && true))));
  (((h145 && h74) && h36) || (((h145 && h98) && h12) || (((h147 && h12) && h96) || (((h147 && h36) && h72) || (((h147 && h68) && h40) || (((h149 && h10) && h96) || (((h149 && h34) && h72) || (((h149 && h66) && h40) || (((h153 && h6) && h96) || (((h153 && h34) && h68) || (((h153 && h66) && h36) || (((h161 && h6) && h88) || (((h161 && h10) && h84) || (((h161 && h14) && h80) || (((h161 && h18) && h76) || (((h161 && h22) && h72) || false))))))))))))))))

theorem eightBlock27_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock27.any (testCover8 g)=expandedEightBlock27 g := by
  rfl

def expandedEightBlock28 (g : BitVec 28) : Bool :=
  let h6 : Bool := ((g.getLsbD 7 && true) || ((!g.getLsbD 7) && true));
  let h10 : Bool := ((g.getLsbD 8 && true) || ((!g.getLsbD 8) && true));
  let h12 : Bool := ((g.getLsbD 13 && true) || ((!g.getLsbD 13) && true));
  let h18 : Bool := ((g.getLsbD 9 && true) || ((!g.getLsbD 9) && true));
  let h20 : Bool := ((g.getLsbD 14 && true) || ((!g.getLsbD 14) && true));
  let h24 : Bool := ((g.getLsbD 18 && true) || ((!g.getLsbD 18) && true));
  let h26 : Bool := ((g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 18 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 18) && true))));
  let h28 : Bool := ((g.getLsbD 13 && (g.getLsbD 14 && (g.getLsbD 18 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 14) && ((!g.getLsbD 18) && true))));
  let h66 : Bool := ((g.getLsbD 11 && true) || ((!g.getLsbD 11) && true));
  let h68 : Bool := ((g.getLsbD 16 && true) || ((!g.getLsbD 16) && true));
  let h70 : Bool := ((g.getLsbD 7 && (g.getLsbD 11 && (g.getLsbD 16 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 11) && ((!g.getLsbD 16) && true))));
  let h72 : Bool := ((g.getLsbD 20 && true) || ((!g.getLsbD 20) && true));
  let h74 : Bool := ((g.getLsbD 8 && (g.getLsbD 11 && (g.getLsbD 20 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 11) && ((!g.getLsbD 20) && true))));
  let h80 : Bool := ((g.getLsbD 23 && true) || ((!g.getLsbD 23) && true));
  let h82 : Bool := ((g.getLsbD 9 && (g.getLsbD 11 && (g.getLsbD 23 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 11) && ((!g.getLsbD 23) && true))));
  let h161 : Bool := ((g.getLsbD 4 && (g.getLsbD 6 && (g.getLsbD 26 && true))) || ((!g.getLsbD 4) && ((!g.getLsbD 6) && ((!g.getLsbD 26) && true))));
  let h163 : Bool := ((g.getLsbD 0 && (g.getLsbD 4 && (g.getLsbD 6 && (g.getLsbD 10 && (g.getLsbD 12 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 0) && ((!g.getLsbD 4) && ((!g.getLsbD 6) && ((!g.getLsbD 10) && ((!g.getLsbD 12) && ((!g.getLsbD 26) && true)))))));
  let h165 : Bool := ((g.getLsbD 1 && (g.getLsbD 4 && (g.getLsbD 6 && (g.getLsbD 15 && (g.getLsbD 17 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 1) && ((!g.getLsbD 4) && ((!g.getLsbD 6) && ((!g.getLsbD 15) && ((!g.getLsbD 17) && ((!g.getLsbD 26) && true)))))));
  let h169 : Bool := ((g.getLsbD 2 && (g.getLsbD 4 && (g.getLsbD 6 && (g.getLsbD 19 && (g.getLsbD 21 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 2) && ((!g.getLsbD 4) && ((!g.getLsbD 6) && ((!g.getLsbD 19) && ((!g.getLsbD 21) && ((!g.getLsbD 26) && true)))))));
  let h177 : Bool := ((g.getLsbD 3 && (g.getLsbD 4 && (g.getLsbD 6 && (g.getLsbD 22 && (g.getLsbD 24 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 3) && ((!g.getLsbD 4) && ((!g.getLsbD 6) && ((!g.getLsbD 22) && ((!g.getLsbD 24) && ((!g.getLsbD 26) && true)))))));
  (((h161 && h26) && h68) || (((h161 && h66) && h28) || (((h161 && h70) && h24) || (((h161 && h74) && h20) || (((h161 && h82) && h12) || (((h163 && h12) && h80) || (((h163 && h20) && h72) || (((h163 && h68) && h24) || (((h165 && h10) && h80) || (((h165 && h18) && h72) || (((h165 && h66) && h24) || (((h169 && h6) && h80) || (((h169 && h18) && h68) || (((h169 && h66) && h20) || (((h177 && h6) && h72) || (((h177 && h10) && h68) || false))))))))))))))))

theorem eightBlock28_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock28.any (testCover8 g)=expandedEightBlock28 g := by
  rfl

def expandedEightBlock29 (g : BitVec 28) : Bool :=
  let h6 : Bool := ((g.getLsbD 7 && true) || ((!g.getLsbD 7) && true));
  let h10 : Bool := ((g.getLsbD 8 && true) || ((!g.getLsbD 8) && true));
  let h12 : Bool := ((g.getLsbD 13 && true) || ((!g.getLsbD 13) && true));
  let h14 : Bool := ((g.getLsbD 7 && (g.getLsbD 8 && (g.getLsbD 13 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 8) && ((!g.getLsbD 13) && true))));
  let h18 : Bool := ((g.getLsbD 9 && true) || ((!g.getLsbD 9) && true));
  let h20 : Bool := ((g.getLsbD 14 && true) || ((!g.getLsbD 14) && true));
  let h22 : Bool := ((g.getLsbD 7 && (g.getLsbD 9 && (g.getLsbD 14 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 9) && ((!g.getLsbD 14) && true))));
  let h24 : Bool := ((g.getLsbD 18 && true) || ((!g.getLsbD 18) && true));
  let h26 : Bool := ((g.getLsbD 8 && (g.getLsbD 9 && (g.getLsbD 18 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 9) && ((!g.getLsbD 18) && true))));
  let h28 : Bool := ((g.getLsbD 13 && (g.getLsbD 14 && (g.getLsbD 18 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 14) && ((!g.getLsbD 18) && true))));
  let h34 : Bool := ((g.getLsbD 10 && true) || ((!g.getLsbD 10) && true));
  let h36 : Bool := ((g.getLsbD 15 && true) || ((!g.getLsbD 15) && true));
  let h38 : Bool := ((g.getLsbD 7 && (g.getLsbD 10 && (g.getLsbD 15 && true))) || ((!g.getLsbD 7) && ((!g.getLsbD 10) && ((!g.getLsbD 15) && true))));
  let h40 : Bool := ((g.getLsbD 19 && true) || ((!g.getLsbD 19) && true));
  let h42 : Bool := ((g.getLsbD 8 && (g.getLsbD 10 && (g.getLsbD 19 && true))) || ((!g.getLsbD 8) && ((!g.getLsbD 10) && ((!g.getLsbD 19) && true))));
  let h44 : Bool := ((g.getLsbD 13 && (g.getLsbD 15 && (g.getLsbD 19 && true))) || ((!g.getLsbD 13) && ((!g.getLsbD 15) && ((!g.getLsbD 19) && true))));
  let h48 : Bool := ((g.getLsbD 22 && true) || ((!g.getLsbD 22) && true));
  let h50 : Bool := ((g.getLsbD 9 && (g.getLsbD 10 && (g.getLsbD 22 && true))) || ((!g.getLsbD 9) && ((!g.getLsbD 10) && ((!g.getLsbD 22) && true))));
  let h52 : Bool := ((g.getLsbD 14 && (g.getLsbD 15 && (g.getLsbD 22 && true))) || ((!g.getLsbD 14) && ((!g.getLsbD 15) && ((!g.getLsbD 22) && true))));
  let h56 : Bool := ((g.getLsbD 18 && (g.getLsbD 19 && (g.getLsbD 22 && true))) || ((!g.getLsbD 18) && ((!g.getLsbD 19) && ((!g.getLsbD 22) && true))));
  let h66 : Bool := ((g.getLsbD 11 && true) || ((!g.getLsbD 11) && true));
  let h177 : Bool := ((g.getLsbD 3 && (g.getLsbD 4 && (g.getLsbD 6 && (g.getLsbD 22 && (g.getLsbD 24 && (g.getLsbD 26 && true)))))) || ((!g.getLsbD 3) && ((!g.getLsbD 4) && ((!g.getLsbD 6) && ((!g.getLsbD 22) && ((!g.getLsbD 24) && ((!g.getLsbD 26) && true)))))));
  let h193 : Bool := ((g.getLsbD 5 && (g.getLsbD 6 && (g.getLsbD 27 && true))) || ((!g.getLsbD 5) && ((!g.getLsbD 6) && ((!g.getLsbD 27) && true))));
  let h195 : Bool := ((g.getLsbD 0 && (g.getLsbD 5 && (g.getLsbD 6 && (g.getLsbD 11 && (g.getLsbD 12 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 0) && ((!g.getLsbD 5) && ((!g.getLsbD 6) && ((!g.getLsbD 11) && ((!g.getLsbD 12) && ((!g.getLsbD 27) && true)))))));
  let h197 : Bool := ((g.getLsbD 1 && (g.getLsbD 5 && (g.getLsbD 6 && (g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 1) && ((!g.getLsbD 5) && ((!g.getLsbD 6) && ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 27) && true)))))));
  (((h177 && h66) && h12) || (((h193 && h6) && h56) || (((h193 && h10) && h52) || (((h193 && h14) && h48) || (((h193 && h18) && h44) || (((h193 && h22) && h40) || (((h193 && h26) && h36) || (((h193 && h34) && h28) || (((h193 && h38) && h24) || (((h193 && h42) && h20) || (((h193 && h50) && h12) || (((h195 && h12) && h48) || (((h195 && h20) && h40) || (((h195 && h36) && h24) || (((h197 && h10) && h48) || (((h197 && h18) && h40) || false))))))))))))))))

theorem eightBlock29_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock29.any (testCover8 g)=expandedEightBlock29 g := by
  rfl

def expandedEightBlock30 (g : BitVec 28) : Bool :=
  let h6 : Bool := ((g.getLsbD 7 && true) || ((!g.getLsbD 7) && true));
  let h10 : Bool := ((g.getLsbD 8 && true) || ((!g.getLsbD 8) && true));
  let h12 : Bool := ((g.getLsbD 13 && true) || ((!g.getLsbD 13) && true));
  let h18 : Bool := ((g.getLsbD 9 && true) || ((!g.getLsbD 9) && true));
  let h20 : Bool := ((g.getLsbD 14 && true) || ((!g.getLsbD 14) && true));
  let h24 : Bool := ((g.getLsbD 18 && true) || ((!g.getLsbD 18) && true));
  let h34 : Bool := ((g.getLsbD 10 && true) || ((!g.getLsbD 10) && true));
  let h36 : Bool := ((g.getLsbD 15 && true) || ((!g.getLsbD 15) && true));
  let h40 : Bool := ((g.getLsbD 19 && true) || ((!g.getLsbD 19) && true));
  let h48 : Bool := ((g.getLsbD 22 && true) || ((!g.getLsbD 22) && true));
  let h197 : Bool := ((g.getLsbD 1 && (g.getLsbD 5 && (g.getLsbD 6 && (g.getLsbD 16 && (g.getLsbD 17 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 1) && ((!g.getLsbD 5) && ((!g.getLsbD 6) && ((!g.getLsbD 16) && ((!g.getLsbD 17) && ((!g.getLsbD 27) && true)))))));
  let h201 : Bool := ((g.getLsbD 2 && (g.getLsbD 5 && (g.getLsbD 6 && (g.getLsbD 20 && (g.getLsbD 21 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 2) && ((!g.getLsbD 5) && ((!g.getLsbD 6) && ((!g.getLsbD 20) && ((!g.getLsbD 21) && ((!g.getLsbD 27) && true)))))));
  let h209 : Bool := ((g.getLsbD 3 && (g.getLsbD 5 && (g.getLsbD 6 && (g.getLsbD 23 && (g.getLsbD 24 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 3) && ((!g.getLsbD 5) && ((!g.getLsbD 6) && ((!g.getLsbD 23) && ((!g.getLsbD 24) && ((!g.getLsbD 27) && true)))))));
  let h225 : Bool := ((g.getLsbD 4 && (g.getLsbD 5 && (g.getLsbD 6 && (g.getLsbD 25 && (g.getLsbD 26 && (g.getLsbD 27 && true)))))) || ((!g.getLsbD 4) && ((!g.getLsbD 5) && ((!g.getLsbD 6) && ((!g.getLsbD 25) && ((!g.getLsbD 26) && ((!g.getLsbD 27) && true)))))));
  (((h197 && h34) && h24) || (((h201 && h6) && h48) || (((h201 && h18) && h36) || (((h201 && h34) && h20) || (((h209 && h6) && h40) || (((h209 && h10) && h36) || (((h209 && h34) && h12) || (((h225 && h6) && h24) || (((h225 && h10) && h20) || (((h225 && h18) && h12) || false))))))))))

theorem eightBlock30_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock30.any (testCover8 g)=expandedEightBlock30 g := by
  rfl

def expandedEightCoverSearch (g : BitVec 28) : Bool :=
  (expandedEightBlock0 g || (expandedEightBlock1 g || (expandedEightBlock2 g || (expandedEightBlock3 g || (expandedEightBlock4 g || (expandedEightBlock5 g || (expandedEightBlock6 g || (expandedEightBlock7 g || (expandedEightBlock8 g || (expandedEightBlock9 g || (expandedEightBlock10 g || (expandedEightBlock11 g || (expandedEightBlock12 g || (expandedEightBlock13 g || (expandedEightBlock14 g || (expandedEightBlock15 g || (expandedEightBlock16 g || (expandedEightBlock17 g || (expandedEightBlock18 g || (expandedEightBlock19 g || (expandedEightBlock20 g || (expandedEightBlock21 g || (expandedEightBlock22 g || (expandedEightBlock23 g || (expandedEightBlock24 g || (expandedEightBlock25 g || (expandedEightBlock26 g || (expandedEightBlock27 g || (expandedEightBlock28 g || (expandedEightBlock29 g || (expandedEightBlock30 g || false)))))))))))))))))))))))))))))))

theorem eightCoverSearch_eq_expanded (g : BitVec 28) :
    eightCoverSearch g=expandedEightCoverSearch g := by
  simp only [eightCoverSearch,eightCandidateCovers,List.any_append,List.any_nil,
    eightBlock0_eq_expanded,
    eightBlock1_eq_expanded,
    eightBlock2_eq_expanded,
    eightBlock3_eq_expanded,
    eightBlock4_eq_expanded,
    eightBlock5_eq_expanded,
    eightBlock6_eq_expanded,
    eightBlock7_eq_expanded,
    eightBlock8_eq_expanded,
    eightBlock9_eq_expanded,
    eightBlock10_eq_expanded,
    eightBlock11_eq_expanded,
    eightBlock12_eq_expanded,
    eightBlock13_eq_expanded,
    eightBlock14_eq_expanded,
    eightBlock15_eq_expanded,
    eightBlock16_eq_expanded,
    eightBlock17_eq_expanded,
    eightBlock18_eq_expanded,
    eightBlock19_eq_expanded,
    eightBlock20_eq_expanded,
    eightBlock21_eq_expanded,
    eightBlock22_eq_expanded,
    eightBlock23_eq_expanded,
    eightBlock24_eq_expanded,
    eightBlock25_eq_expanded,
    eightBlock26_eq_expanded,
    eightBlock27_eq_expanded,
    eightBlock28_eq_expanded,
    eightBlock29_eq_expanded,
    eightBlock30_eq_expanded]
  rfl

end A403114
