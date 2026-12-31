import Lean
import ChannelTriadic.Core
import ChannelTriadic.ChannelGraph
import ChannelTriadic.TriadicChannel21

/-! Kernel audit: every constant (including compiler-generated ones) defined in each of the three
modules, with its axioms. Run: `lake env lean AuditChannelTriadic.lean`. Target: "with axioms: 0". -/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mods : List Name := [
    `ChannelTriadic.Core,
    `ChannelTriadic.ChannelGraph,
    `ChannelTriadic.TriadicChannel21
  ]
  let mut grand := 0
  let mut grandBad := 0
  for m in mods do
    let mut total := 0
    let mut bad : Array (Name × Array Name) := #[]
    for (name, _) in env.constants.toList do
      match env.getModuleIdxFor? name with
      | some idx =>
        if env.header.moduleNames[idx.toNat]! == m then
          total := total + 1
          let axs ← collectAxioms name
          if !axs.isEmpty then bad := bad.push (name, axs)
      | none => pure ()
    IO.println s!"{m}: {total} constants, with axioms: {bad.size}"
    for (n, a) in bad do
      IO.println s!"  {n}: {a}"
    grand := grand + total
    grandBad := grandBad + bad.size
  IO.println s!"TOTAL: {grand} constants, with axioms: {grandBad}"
