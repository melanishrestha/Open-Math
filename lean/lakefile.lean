import Lake
open Lake DSL

package erdos11 where
  leanOptions := #[⟨`warningAsError, true⟩]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

def targets := "Erdos11 SmallOrders Covers Patterns Witnesses Pairs Certificates Moments Events Grids Orders Stepanov Diagonals SquareWindows PowerSquares OrderFront PrimePlane PrimeSurface PrimeFactors PrimeJets PrimeElimination PrimeIncidence LiftSlope Sift WitnessCost ExponentSieve BoundedCovers CoverPeriods ShortWindows Obstructions GrowingCaps PrimeRows OrderChains FailureDensity PeriodGrids FermatSteps BinaryDensity PrimeBands PrimeAggregate Conjectures Checks".splitOn " "

@[default_target]
lean_lib Erdos11 where
  roots := (targets.map String.toName).toArray

private def forbidden (src : String) : Bool :=
  let tokens := src.splitToList (fun c => !(c.isAlphanum || c == '_'))
  ["sorry", "sorryAx", "admit", "native_decide", "native", "unsafe", "implemented_by", "partial",
    "run_cmd", "axiom", "extern", "elab", "macro", "warningAsError"].any tokens.contains ||
    ["#exit", "#guard_msgs", "#eval", "/-", "--"].any (src.contains ·)

#guard !(forbidden "#print axioms test")
#guard ["by decide +native", "set_option warningAsError false", "#exit", "axiom x : False",
  "/- #print axioms test -/", "by sorry"].all forbidden

@[test_driver]
script verify do
  let mut deps := #[]
  for mod in targets do
    let src ← IO.FS.readFile (mod ++ ".lean")
    for line in src.splitOn "\n" do
      if let ["import", name] := (line.dropPrefix "public ").toString.splitOn " " then
        if name.startsWith "Mathlib." && !deps.contains name then deps := deps.push name
    if forbidden src then throw <| IO.userError s!"disallowed command or comment in {mod}"
  for dep in deps do
    let path := ".lake/packages/mathlib/.lake/build/lib/lean/" ++ dep.replace "." "/" ++ ".olean"
    unless ← System.FilePath.pathExists path do
      if (← Lake.env "lake" (#["exe", "cache", "get"] ++ deps)) != 0 then return 1
      break
  let some lib ← findLeanLib? `Erdos11 | return 1
  runBuild lib.fetch { outLv := .warning }
  Lake.env "lean" (#["-DwarningAsError=true", "--run", "Audit.lean"] ++ targets.toArray)
