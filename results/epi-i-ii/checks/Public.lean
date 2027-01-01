import EPI.I_II.Manuscript
import Lean.Util.CollectAxioms

/-! Check the public declarations and the supplementary manuscript results. -/
open Lean
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

run_cmd do
  let env ← getEnv
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let lines ← IO.FS.lines (dir / "public-names.txt")
  let mut seen : NameSet := {}
  for line in lines do
    let n := line.trimAscii.toString.toName
    if seen.contains n then throwError "Repeated entry {n}"
    seen := seen.insert n
    unless env.contains n do throwError "Missing declaration {n}"
    for a in (← collectAxioms n) do
      unless #[`propext, `Quot.sound, `Classical.choice].contains a do
        throwError "Unexpected axiom {a} in {n}"
  unless lines.size == 16927 do throwError "Unexpected number of declarations"
  IO.println s!"PASS {lines.size} distinct declarations and their axiom dependencies"
