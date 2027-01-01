import Lean.Elab.Command
import Lean.Util.FoldConsts
import Lean.Util.ReplaceExpr

/-!
Expand the *type* of each proved result, preserving sharing of closed subexpressions. No postulates, proof-erasure, auxiliary hypotheses, changes to
the statement or external constants are permitted. Lean checks the proof
of the original statement directly at the resulting type.
-/
namespace EPI.I_II.Expand
open Lean
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def standard (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => #[`Init, `Std, `Lean, `Mathlib].contains env.header.moduleNames[i.toNat]!.getRoot
  | none => false

private def fields := #[`I, `X, `leftIndex, `left, `rightIndex, `right, `coversTop]
private def common := `CategoryTheory.GrothendieckTopology.CoversTop.commonRefinement
private def recordName := `CategoryTheory.GrothendieckTopology.CoversTop.CommonRefinement

/-- Inline the projections of the concrete cover refinement in the
quasicoherence proof. Its record is not part of the mathematical data. -/
private partial def reduceCover (env : Environment) (e : Expr) : Expr :=
  e.replace fun t => Id.run do
    if let .letE _ _ v b _ := t then
      if v.getAppFn.isConstOf common then
        return some (reduceCover env (b.instantiate1 v))
    if !t.isApp then return none
    let .const n _ := t.getAppFn | return none
    if n.getPrefix != recordName then return none
    let i := fields.idxOf n.getString!.toName
    if i == fields.size then return none
    let args := t.getAppArgs
    for h : j in [:args.size] do
      let r := args[j]
      let .const c us := r.getAppFn | continue
      if c != common then continue
      let some ci := env.find? c | continue
      let some v := ci.value? | continue
      let p := (mkAppN (v.instantiateLevelParams ci.levelParams us) r.getAppArgs).headBeta
      let a := p.getAppArgs
      if !p.getAppFn.isConstOf (recordName ++ `mk) then continue
      let u := mkAppN a[a.size - fields.size + i]! (args.extract (j+1) args.size)
      return some (reduceCover env u)
    return none

private structure Table where
  dict : Std.HashMap Expr Expr := {}

private def bind (tab : Table) (e : Expr) : Expr :=
  e.replace fun x => if x.isConst then tab.dict[x]? else none

private partial def addTerms (env : Environment) (e : Expr) : StateT Table CoreM Unit := do
  e.forEach fun t => do
    let .const n us := t | return
    if standard env n || (← get).dict.contains t then return
    -- Only a proof of divisibility is replaced. The kernel checks
    -- definitional equality, including the proposition of that proof.
    let src := if n == `EPI.Incidence.Coble.TwoWeights.special_higher then
        `EPI.I_II.Explicit.Smoothing.reduceTop else n
    let some ci := env.find? src | throwError "Unknown constant {src}"
    let some val := ci.value? (allowOpaque := true) | throwError "Cannot expand {n}"
    let prep := fun v : Expr =>
      reduceCover env (v.instantiateLevelParams ci.levelParams us)
    let body := prep val
    addTerms env body
    let tab ← get
    set ({dict := tab.dict.insert t (bind tab body)} : Table)

def inlineType (e : Expr) : CoreM Expr := do
  let env ← getEnv
  let (_, tab) ← (addTerms env e).run {}
  let out := bind tab e
  for c in out.getUsedConstants do
    unless standard env c do throwError "Residual constant {c}"
  return out

/-- Use the source proofs themselves, checked by the kernel against a
right-associated conjunction of the expanded types. -/
def install (name : Name) (sources : Array Name) : CoreM Unit := do
  let mut parts := #[]
  for n in sources do
    let ci ← getConstInfo n
    unless ci.isTheorem do throwError "Not a theorem: {n}"
    let ls := ci.levelParams.map (fun _ => Level.zero)
    let t := ci.type.instantiateLevelParams ci.levelParams ls
    parts := parts.push (← inlineType t, t, mkConst n ls)
  let mut (statement, original, proof) := parts.back!
  for (a,b,c) in parts.pop.reverse do
    proof := mkApp4 (mkConst ``And.intro) b original c proof
    statement := mkApp2 (mkConst ``And) a statement
    original := mkApp2 (mkConst ``And) b original
  addDecl (.thmDecl { name, levelParams := [], type := statement, value := proof })

end EPI.I_II.Expand
