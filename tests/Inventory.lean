import Erdos11
import Certificate
import Cover
import Saturation
import Ordinary
import Gap
import SmallOrders
import OrderCount
import Flex
import Cost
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
