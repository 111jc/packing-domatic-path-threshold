import Lean.Replay

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let source ← importModules #[{module := `PathThreshold}] {} 0
  let base ← importModules #[{module := `Init}, {module := `Std}] {} 0
  let roots := [`PathThreshold.first_jump, `PathThreshold.first_orders,
                `PathThreshold.twelve_obstruction, `PathThreshold.endpoint_lower,
                `PathThreshold.two_end_count, `PathThreshold.order_bound]
  let mut facts : Std.HashMap Name ConstantInfo := {}
  let mut todo := roots
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if base.contains name || facts.contains name then continue
    let some info := source.find? name | throw <| IO.userError s!"Missing dependency: {name}"
    if let .axiomInfo _ := info then throw <| IO.userError s!"New proof dependency axiom: {name}"
    if info.isUnsafe || info.isPartial then throw <| IO.userError s!"Non-total proof dependency: {name}"
    facts := facts.insert name info
    todo := info.getUsedConstantsAsSet.toList ++ todo
    if let .inductInfo i := info then todo := i.all ++ i.ctors ++ todo
  IO.println s!"Replaying {facts.size} declarations in the mathematical dependency closure over fresh Init + Std."
  let checked ← Environment.replay facts base
  for name in roots do
    unless checked.contains name do throw <| IO.userError s!"Missing {name}"
    IO.println s!"Kernel replay OK: {name}"
  IO.println "Additional axioms in the proof closure: 0. The trace reconstruction metaprogram is outside the replay environment."
