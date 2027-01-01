import EPI.I_II.Explicit
import Lean.Util.CollectAxioms

open Lean
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false
run_cmd do
  let key := `EPI.I_II.simultaneous_explicit
  let env ← getEnv
  let some ci := env.find? key | throwError "Missing public theorem"
  unless ci.isTheorem do throwError "Expected a proof"
  let mut t := ci.type
  let tags := #["I.A+B", "I.exists", "I.pair", "II.A", "II.B", "II.3.1", "all"]
  let mut i := 0
  for tag in tags do
    i := i+1
    if i < 6 && !t.isAppOfArity ``And 2 then throwError "Expected a conjunction at {tag}"
    let part := if i < 6 then t.getAppArgs[0]! else if i == 6 then t else ci.type
    if i < 6 then t := t.getAppArgs[1]!
    let cs := part.getUsedConstants
    if tag == "all" && cs.size != 1320 then throwError "Statement constants changed"
    let mut math := 0
    for c in cs do
      let some j := env.getModuleIdxFor? c | throwError "No defining module for {c}"
      let m := env.header.moduleNames[j.toNat]!
      unless #[`Init,`Std,`Lean,`Mathlib].contains m.getRoot do
        throwError "External constant {c} from {m} in {tag}"
      if m.getRoot == `Mathlib then math := math+1
    IO.println s!"PASS {tag}  Lean={cs.size - math}  Mathlib={math}  other=0  total={cs.size}"
  for n in #[key,`EPI.I_II.Explicit.Minimum.minimal_iff_chart,
      `EPI.I_II.Explicit.Minimum.veryGeneral_iff_minimal,`EPI.I_II.Explicit.Minimum.has_chart] do
    let ax ← collectAxioms n
    for a in ax do
      unless #[`propext,`Quot.sound,`Classical.choice].contains a do
        throwError "Unexpected axiom {a} of {n}"
    IO.println s!"PASS {n} {ax}"
open Lean Meta Elab Command in
run_cmd do
  liftTermElabM do
    let stmt := (← getConstInfo `EPI.I_II.simultaneous_explicit).type.getAppArgs[0]!
    forallBoundedTelescope stmt (some 1) fun xs body => do
      let .forallE _ hyp _ _ ← whnf body | throwError "Missing antecedent"
      let pred ← mkAppM `EPI.I_II.Explicit.Minimum.Minimal #[xs[0]!]
      unless (← isDefEq hyp pred) do throwError "Antecedent differs from the minimum predicate"
      IO.println "PASS I.A+B antecedent = simultaneous minimum over distinct projective tuples"

set_option maxRecDepth 65536 in
example : ∃ P, EPI.I_II.Explicit.Minimum.Minimal P :=
  EPI.I_II.simultaneous_explicit.2.1
