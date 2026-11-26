import Lean
import Formal22.MainResults
import Formal22.GlobalRecolour
import Formal22.ConflictPaths
import Formal22.BipartiteDefect
import Formal22.OddCactusReduction
import Formal22.OddCactusBundle

/-! Fail the build if any theorem in the project namespace acquires an
unlisted axiom. Explicit mathematical premises remain visible in the theorem type. -/
open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut total := 0
  for (name, ci) in env.constants.toList do
    if (`Formal22).isPrefixOf name then
      match ci with
      | .thmInfo _ =>
        let deps ← collectAxioms name
        for dep in deps do
          unless allowed.contains dep do
            throwError "{name} depends on an unapproved axiom: {dep}"
        total := total + 1
      | _ => pure ()
  unless total > 0 do throwError "No project theorem was audited."
