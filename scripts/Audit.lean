module

public meta import Lean.Elab.Command
import all Introselect
import all Introselect.Alternating
import all Introselect.Average
import all Introselect.Band
import all Introselect.Defs
import all Introselect.Descending
import all Introselect.Endgame
import all Introselect.Entry
import all Introselect.Fallback
import all Introselect.Kernel
import all Introselect.Median
import all Introselect.Mirror
import all Introselect.Rotation
import all Introselect.Segments
import all Palomar.Solution

/-!
# Axiom audit

Full imports expose proofs of private and auxiliary declarations. Check every
declaration originating in the project library or the proof module, and report
the dependencies of each comparison target.
-/

open Lean Elab Command

namespace Audit

meta def permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit" : command => do
  let env ← getEnv
  let mut targets : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`Introselect).isPrefixOf m || m == `Palomar.Solution then
      for name in data.constNames do
        let axioms ← liftCoreM <| collectAxioms name
        unless axioms.all permitted.contains do
          throwError m!"Unexpected axiom dependency of {name}: {axioms}"
        if m == `Palomar.Solution && name.getPrefix == `IntroselectChallenge then
          targets := targets.insert name
          logInfo m!"{name} uses {axioms}"
  if targets.isEmpty then throwError "No comparison targets found"

end Audit

#audit
