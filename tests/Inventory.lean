import Erdos11
import Certificate
import Cover
import Saturation
import Ordinary
import Gap
import SmallOrders
import OrderCount
import Entropy
import Flex
import Support
import WordCover
import Fiber
import Patterns
import Joint
import Run
import Kernel
import Exact
import Roots
import Proth
import Blocks
import Late
import JointLate
import Transfer
import HighBits
import ZeroRoots
import Cost
import Thousand
import Density
import Natural
import Diagonal
import Slots
import Third
import RefinedUpper
import RefinedLower
import Bessel
import ResidueMoment
import PairMoment
import CliqueProjection
import WeightedClique
import ReverseFourier
import ReverseWeight
import WalkBound
import WalkLower
import ThreeWalk
import Deletion
import LowLabel
import Clipping
import Spectrum
import Restriction
import Common
import SignedLift
import OrderedLemma
import LocalBudget
import Pressure
import GcdGrid
import ResidueOverlap
import ResidueGrid
import GraphGrid
import DoubleRoot
import PairField
import PairZero
import PairGrid
import PairCost
import PairProgression
import PairCover
import PairObstruction
import Lean.Util.CollectAxioms

open Lean

run_cmd do
  let env ← getEnv
  for imp in env.header.imports do
    let mod := imp.module
    if mod == `Init || mod == `Lean.Util.CollectAxioms then continue
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    IO.println s!"module {mod}"
    for decl in env.header.moduleData[idx.toNat]!.constants do
      let name := decl.name
      for dep in (← collectAxioms name) do
        unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "unapproved dependency {dep} of {name}"
      if let .thmInfo _ := decl then
        unless isPrivateName name do
          IO.println s!"theorem {mod} {name}"
