import A403114Lean.CachedTwentyInput
import A403114Lean.RearCases
open A403114 Lean

/-- Emit mathematical clause data; diagnostics go to stderr, JSON lines to stdout. -/
def main (args : List String) : IO UInt32 := do
  if !args.isEmpty then throw (IO.userError "no arguments expected")
  for k in List.finRange 2 do
    let c := extractedConditions (rearCase k)
    let flags := lexicographicFlagList c
    let n := 64 + flags.length
    IO.eprintln s!"case {k.val}: flags={flags.length}, variables={n}"
    let cs := cachedNumberedClauses c flags (lexicographicNumbering c)
    let ints := cs.map (fun cl => cl.map encodeDimacsLiteral)
    IO.eprintln s!"case {k.val}: generated clauses={cs.length}"
    let obj := Json.mkObj [("case", toJson k.val), ("variables", toJson n),
      ("clauses", toJson ints)]
    IO.println obj.compress
    (← IO.getStdout).flush
  return 0
