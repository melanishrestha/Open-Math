import Lean.Replay

open Lean

private def allowed (deps : Array Name) : Bool :=
  deps.all (#[`propext, `Classical.choice, `Quot.sound].contains ·)

private def complete (actual expected : List Name) : Bool :=
  !expected.isEmpty && expected.eraseDups == expected &&
    actual.mergeSort Name.lt == expected.mergeSort Name.lt

#guard allowed #[]
#guard allowed #[`propext, `Quot.sound]
#guard allowed #[`propext, `Classical.choice, `Quot.sound]
#guard [`sorryAx, `Independent.assumption, `propextX, `ClassicalXchoice, `QuotXsound].all
  (fun n => !allowed #[`propext, n])
#guard complete [`a, `b] [`b, `a]
#guard !complete [] []
#guard !complete [`a] [`a, `b]
#guard !complete [`a, `a, `b] [`a, `b]
#guard !complete [`a, `b, `c] [`a, `b]
#guard !complete [`a, `a] [`a, `a]

private def generated : List Name := [
  `Erdos11.frequency.eq_1, `Erdos11.orderDepth._proof_1,
  `Erdos11.orderDepth.eq_1, `Erdos11.orderDepth.eq_2,
  `Erdos11.PrimeRows.gapResidue.eq_1, `Erdos11.PrimeRows.primitiveMass.eq_1,
  `Erdos11.PrimeRows.indexedRows.eq_1, `Erdos11.PrimeRows.Heavy._proof_1,
  `Erdos11.PrimeRows.row.eq_1,
  `Erdos11.Diagonal.oneScore.eq_1, `Erdos11.Diagonal.score.eq_1,
  `Erdos11.Width.charge.eq_1, `Erdos11.Width.cost.eq_1,
  `Erdos11.Width.rate.eq_1, `Erdos11.fermatLayer.eq_1,
  `Erdos11.fermatMass.eq_1, `Erdos11.fermatPrefix.eq_1,
  `Erdos11.orderReciprocal.eq_1, `Erdos11.smoothMassBound.eq_1,
  `Erdos11.ForbiddenResidues.excess, `Erdos11.ForbiddenResidues.nonempty,
  `Erdos11.ForbiddenResidues.primes, `Erdos11.ForbiddenResidues.range,
  `Erdos11.IntervalSieve.fraction.eq_1, `Erdos11.IntervalSieve.mass.eq_1,
  `Erdos11.IntervalSieve.sifted.eq_1, `Erdos11.IntervalSieve.size.eq_1,
  `Erdos11.IntervalSieve.volume.eq_1, `Erdos11.ShortStride.avoid,
  `Erdos11.ShortStride.bound, `Erdos11.ShortStride.pos,
  `Erdos11.ShortStride.smooth, `Erdos11.ShortStride.start,
  `Erdos11.StrideTransfer.hit, `Erdos11.StrideTransfer.residual,
  `Erdos11.StrideTransfer.sieve, `Erdos11.StrideTransfer.stride,
  `Erdos11.StrideTransfer.total, `Erdos11.growthCap.eq_1,
  `Erdos11.shortStrideExponent.eq_1, `Erdos11.sieveDen.eq_1,
  `Erdos11.sieveGap.eq_1, `Erdos11.strongPrimes.eq_1,
  `Erdos11.blockSize.eq_1, `Erdos11.digitLoss.eq_1, `Erdos11.periodBits.eq_1,
  `Erdos11.periodCharge.eq_1, `Erdos11.periodCost.eq_1,
  `Erdos11.ExpSieve.factor.eq_1, `Erdos11.ExpSieve.survivors.eq_1,
  `Erdos11.gapExponent.eq_1, `Erdos11.strongGap.eq_1,
  `Erdos11.capGap.eq_1, `Erdos11.coverCheck.eq_1,
  `Erdos11.capDepth.eq_1,
  `Erdos11.largeBlockers._proof_1, `Erdos11.pairTarget.eq_1, `Erdos11.sift.eq_1,
  `Erdos11.lowWieferichPairs.eq_1, `Erdos11.activeWieferichPairs.eq_1, `Erdos11.lowWieferich.eq_1,
  `Erdos11.OddPrimes.eq_1, `Erdos11.pairShift.eq_1,
  `Erdos11.pairHits.eq_1, `Erdos11.pairHitResidues._proof_1,
  `Erdos11.OrderFront.allowance.eq_1,
  `Erdos11.OrderFront.bases.eq_1,
  `Erdos11.OrderFront.decode._proof_1,
  `Erdos11.OrderFront.decode._proof_2,
  `Erdos11.OrderFront.early.eq_1,
  `Erdos11.OrderFront.factor.eq_1,
  `Erdos11.OrderFront.lastJump.eq_1,
  `Erdos11.OrderFront.load.eq_1,
  `Erdos11.OrderFront.rate.eq_1,
  `Erdos11.OrderFront.reserve._proof_1,
  `Erdos11.OrderFront.reserve.eq_1,
  `Erdos11.OrderFront.rz.eq_1,
  `Erdos11.OrderFront.table.eq_1,
  `Erdos11.OrderFront.trial.eq_1,
  `Erdos11.OrderFront.uniform.eq_1,
  `Erdos11.OrderFront.unitCount.eq_1,
  `Erdos11.Diagonal.tags.eq_1, `Erdos11.Diagonal.weight.eq_1,
  `Erdos11.Diagonal.charge._proof_1, `Erdos11.Diagonal.charge.eq_1,
  `Erdos11.Diagonal.c.eq_1, `Erdos11.pairIndices.eq_1,
  `Erdos11.oddFree.eq_1, `Erdos11.halfWeight.eq_1, `Erdos11.halfWeight.eq_2,
  `Erdos11.halfAllowance.eq_1, `Erdos11.halfAllowance.eq_2,
  `Erdos11.ordinaryCyclo._proof_1, `Erdos11.pairWeight.eq_1, `Erdos11.coverPeriod.eq_1,
  `Erdos11.Ordered.success.congr_simp,
  `Erdos11.ExponentCover._proof_1, `Erdos11.Ordered.Z.eq_1,
  `Erdos11.Ordered.compatible.congr_simp, `Erdos11.Ordered.compatible.eq_1,
  `Erdos11.Ordered.independent.eq_1, `Erdos11.Ordered.mean.congr_simp, `Erdos11.Ordered.mean.eq_1,
  `Erdos11.Ordered.mean.eq_2, `Erdos11.Ordered.splitScore.eq_1, `Erdos11.Ordered.splitScore.eq_2,
  `Erdos11.Ordered.success.eq_1, `Erdos11.bitEntropy._proof_1, `Erdos11.blockGrid.eq_1,
  `Erdos11.blockGrid.eq_2, `Erdos11.blockList.eq_1, `Erdos11.blockList.eq_2,
  `Erdos11.crossBound.eq_1, `Erdos11.cyclicSum.congr_simp, `Erdos11.cyclicSum.eq_1,
  `Erdos11.diagonalShift.eq_1, `Erdos11.diffWeight.eq_1, `Erdos11.fourCliqueMass.eq_1,
  `Erdos11.gap.eq_1, `Erdos11.missed.eq_1, `Erdos11.moreW.eq_1,
  `Erdos11.multiplicityOf.congr_simp, `Erdos11.multiplicityOf.eq_1, `Erdos11.oddGap.eq_1,
  `Erdos11.pairValues._proof_1, `Erdos11.pairValues.eq_1, `Erdos11.powerSum.eq_1,
  `Erdos11.residueGraph.eq_1, `Erdos11.residueGraphCount.eq_1, `Erdos11.residuePair.congr_simp,
  `Erdos11.residuePair.eq_1, `Erdos11.residuePairMean.congr_simp, `Erdos11.residuePairMean.eq_1,
  `Erdos11.residueRectangle.eq_1, `Erdos11.residueSum.eq_1, `Erdos11.sharedWeight.eq_1,
  `Erdos11.signedPairWeight.eq_1, `Erdos11.smallerPairs.eq_1, `Erdos11.spectralConvolution.eq_1,
  `Erdos11.spectrumEnergy.congr_simp, `Erdos11.squareChain.eq_1, `Erdos11.squareChain.eq_2,
  `Erdos11.squareOrder.eq_1, `Erdos11.square_hit_moment._proof_1, `ZMod.castHom.congr_simp,
  `ZMod.stdAddChar.congr_simp]

private def readCompiled (n : Name) : IO ModuleData := do
  let f : System.FilePath := ".lake/build/lib/lean" / (n.toString ++ ".olean")
  let parts := #[f, OLeanLevel.server.adjustFileName f, OLeanLevel.private.adjustFileName f]
  let some (data, _) := (← readModuleDataParts parts).back? | throw (IO.userError s!"missing {n}")
  return data

private def dependencies (kernel : Kernel.Environment)
    (aux : Std.HashMap Name ConstantInfo) (roots : List Name) : IO Nat := do
  let mut seen : NameSet := {}
  let mut todo := roots ++ aux.keys
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := kernel.find? n <|> aux[n]? | throw <| IO.userError s!"missing dependency {n}"
    if let .axiomInfo _ := ci then
      unless allowed #[n] do throw <| IO.userError s!"unapproved axiom {n}"
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do todo := dep :: todo
  return seen.size

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  let files ← (System.FilePath.mk ".").walkDir (fun p => pure (p.fileName != some ".lake"))
  let mut sources := []
  for p in files do
    if p.extension != some "lean" then continue
    unless p.parent == some (System.FilePath.mk ".") do
      throw <| IO.userError s!"unexpected nested source {p}"
    if let some s := p.fileStem then
      unless ["lakefile", "Audit"].contains s do sources := s.toName :: sources
  unless complete sources mods && mods.contains `Checks do
    throw <| IO.userError s!"sources {sources}, targets {mods}"
  let mut imports : Array Import := #[]
  let mut laws : Std.HashMap Name ConstantInfo := {}
  let mut aux : Std.HashMap Name ConstantInfo := {}
  let mut declarations := []
  let mut reports := []
  for mod in mods do
    let data ← readCompiled mod
    for dep in data.imports do
      if mods.contains dep.module then continue
      unless dep.module == `Init || (`Mathlib).isPrefixOf dep.module do
        throw <| IO.userError s!"unexpected import {dep.module}"
      unless imports.any (·.module == dep.module) do
        imports := imports.push { module := dep.module }
    for decl in data.constants do
      let n := decl.name
      if decl matches .axiomInfo _ then throw <| IO.userError s!"untrusted declaration {n}"
      if decl.isUnsafe || decl.isPartial then
        unless data.constNames.contains n.getPrefix &&
            ((n.toString.endsWith "._unsafe_rec" && decl.isPartial) ||
              (n.toString.endsWith ".ctorIdx._impl" && decl.isUnsafe)) do
          throw <| IO.userError s!"untrusted implementation {n}"
        aux := aux.insert n decl
        continue
      if let some prev := laws[n]? then
        unless prev == decl do throw <| IO.userError s!"conflicting declarations for {n}"
      laws := laws.insert n decl
      if let .thmInfo _ := decl then
        unless isPrivateName n do
          declarations := n :: declarations
    unless mod == `Checks do
      let src ← IO.FS.readFile (mod.toString ++ ".lean")
      for line in src.splitOn "\n" do
        if line.startsWith "#print axioms " then
          let n := (line.dropPrefix "#print axioms ").toString.toName
          let n := if (`Erdos11).isPrefixOf n then n else `Erdos11 ++ n
          unless data.constNames.contains n do throw <| IO.userError s!"unowned report {n} in {mod}"
          reports := n :: reports
  unless complete declarations (reports ++ generated) do
    throw <| IO.userError s!"missing {declarations.filter (! (reports ++ generated).contains ·)}, extra {(reports ++ generated).filter (! declarations.contains ·)}"
  let base ← importModules imports {}
  let kernel ← base.toKernelEnv.replay laws
  let count ← dependencies kernel aux laws.keys
  IO.println s!"{reports.length} public theorems. Replayed {laws.size} declarations. Audited {count} dependencies."
