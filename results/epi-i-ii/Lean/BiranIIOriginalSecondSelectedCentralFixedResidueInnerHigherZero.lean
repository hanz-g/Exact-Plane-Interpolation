import BiranIIOriginalSecondSelectedCentralFixedResidueHigherJointComparison
import BiranIIOriginalSecondSelectedCentralVerticalHigherVanishing
import BiranIIOriginalSecondSelectedCentralFixedResidueSeamGammaRoster
import BiranIIOriginalSecondSelectedVerticalRosterFixedResidue
import BiranIINativeRationalPointFrameChoice
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! The actual original selected central residue has every inner
component higher-acyclic, on the same alpha and actual chart roster.
The strict original U theorem supplies all marked lifts, integrality
and nonempty off-center opens; the original Gamma theorem supplies
the literal central frame. No new geometry is assumed. -/
namespace BiranII.OriginalCentralInnerHigherZero
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
def SelectedAllInnerHigherZero {X : Scheme.{u}} {ι : Type w}
    (J : ι → X.IdealSheafData) (M : X.Modules) : Prop :=
  ∀ (i : ι) (nHigher : ℕ),
    Subsingleton (Cohomology ((Scheme.Modules.pullback (J i).subschemeι).obj M) (nHigher+2))
end
end BiranII.OriginalCentralInnerHigherZero

namespace BiranII.OriginalSecondSelectedCentralFixedResidueInnerHigherZero
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false

private theorem weakExists.{v} {T : Sort v} {P Q : T → Prop}
    (h : ∃ x, P x ∧ Q x) : ∃ x, P x := by
  obtain ⟨x,hP,_⟩ := h
  exact ⟨x,hP⟩

private def explicitChoose (h : Expr) : MetaM (Expr × Expr) := do
  let t ← whnf (← inferType h)
  unless t.isAppOfArity ``Exists 2 do throwError "Expected exact actual local existence witness"
  let .const _ us := t.getAppFn | throwError "Expected Exists head"
  let a := t.getAppArgs
  return (mkApp3 (Lean.mkConst ``Classical.choose us) a[0]! a[1]! h,
    mkApp3 (Lean.mkConst ``Classical.choose_spec us) a[0]! a[1]! h)

private def explicitAnd (h : Expr) : MetaM (Expr × Expr) := do
  let t ← whnf (← inferType h)
  unless t.isAppOfArity ``And 2 do throwError "Expected actual original conjunction"
  let a := t.getAppArgs
  return (mkApp3 (Lean.mkConst ``And.left) a[0]! a[1]! h,
    mkApp3 (Lean.mkConst ``And.right) a[0]! a[1]! h)

private def weakGraph (h : Expr) : MetaM Expr := do
  let .forallE n d _ bi := (← inferType h) | throwError "Expected original strong chart graph roster"
  withLocalDecl n bi d fun a => do
    let ha := mkApp h a
    let t ← whnf (← inferType ha)
    unless t.isAppOfArity ``Exists 2 do throwError "Expected strong actual chart graph witness"
    let .const _ us := t.getAppFn | throwError "Expected strong graph Exists head"
    let as := t.getAppArgs
    let .lam m dom body mbi := as[1]! | throwError "Expected actual graph witness predicate"
    unless body.isAppOfArity ``And 2 do throwError "Expected actual strong graph first conjunct"
    let ab := body.getAppArgs
    let P := Expr.lam m dom ab[0]! mbi
    let Q := Expr.lam m dom ab[1]! mbi
    let out := mkAppN (Lean.mkConst ``weakExists us) #[as[0]!,P,Q,ha]
    mkLambdaFVars #[a] out

private def allCoordinates (ι h : Expr) : MetaM (Expr × Expr × Expr) :=
  withLocalDeclD `i ι fun i => do
    let (c,hc) ← explicitChoose (mkApp h i)
    let (hk,he) ← explicitAnd hc
    return (← mkLambdaFVars #[i] c, ← mkLambdaFVars #[i] hk, ← mkLambdaFVars #[i] he)


private def explicitNonempty (h : Expr) : MetaM Expr := do
  let t ← whnf (← inferType h)
  unless t.isAppOfArity ``Nonempty 1 do throwError "Expected actual local nonempty line isomorphism"
  let .const _ us := t.getAppFn | throwError "Expected local Nonempty head"
  return mkApp2 (Lean.mkConst ``Classical.choice us) t.getAppArgs[0]! h

private def actualAllInnerProof (xs : Array Expr) : MetaM Expr := do
  unless xs.size == 53 do throwError "Original all-inner common forall count differs"
  let initial := (xs.toList.take 24).toArray
  let lv := [Level.param `u,Level.param `w,Level.param `w']
  let hg ← weakGraph xs[47]!
  let (coord,hKer,hEta) ← allCoordinates xs[6]! xs[34]!
  let gammaArgs := initial ++ #[
    xs[24]!,xs[25]!,xs[26]!,xs[27]!,xs[28]!,xs[29]!,xs[30]!,xs[31]!,
    xs[33]!,xs[34]!,xs[35]!,xs[36]!,xs[37]!,xs[38]!,xs[39]!,xs[40]!,xs[41]!,xs[42]!,xs[43]!,
    xs[44]!,xs[45]!,xs[46]!,hg,xs[48]!,xs[49]!,xs[50]!,xs[51]!,xs[52]!]
  unless gammaArgs.size == 52 do throwError "Actual frame roster argument count differs"
  let gamma := mkAppN (Lean.mkConst ``BiranII.OriginalSecondSelectedCentralFixedResidueSeamGammaRoster.actual_original_second_selected_fixed_residue_seam_Gamma_roster lv) gammaArgs
  let (hFrame,_) ← explicitAnd gamma
  let uArgs := initial ++ #[
    xs[33]!,xs[24]!,xs[25]!,xs[26]!,xs[27]!,xs[28]!,xs[29]!,xs[30]!,xs[31]!,coord,hKer,hEta,
    xs[44]!,xs[45]!,xs[46]!,xs[48]!,xs[49]!,xs[50]!,xs[51]!,xs[52]!]
  unless uArgs.size == 44 do throwError "Actual given-alpha roster argument count differs"
  let u := mkAppN (Lean.mkConst ``BiranII.OriginalSecondSelectedVerticalRosterFixedResidue.actual_original_second_selected_vertical_roster_integral_on_given_residue lv) uArgs
  let (hOpen,hRest) ← explicitAnd u
  let (hFlat,hRoster) ← explicitAnd hRest

  let p ← withLocalDeclD `i xs[6]! fun i => do
    let (vE,hVE) ← explicitChoose (mkApp hRoster i)
    let (hvE,hGeom) ← explicitAnd hVE
    let (hEInt,hGeomRest) ← explicitAnd hGeom
    let (hW,hBInt) ← explicitAnd hGeomRest
    let (coord_i,hCoord_i) ← explicitChoose (mkApp xs[34]! i)
    let (hKer_i,hEta_i) ← explicitAnd hCoord_i
    let frame := mkAppN (Lean.mkConst ``BiranII.NativeRationalPointFrameChoice.actual_native_rational_point_frame_choice [Level.param `u])
      #[xs[0]!,xs[2]!,xs[4]!,mkApp xs[8]! i,xs[42]!,xs[43]!]
    let (U₀,hFrame₀) ← explicitChoose frame
    let (p₀,hFrame₁) ← explicitChoose hFrame₀
    let (hp₀,he₀) ← explicitAnd hFrame₁
    let e₀ ← explicitNonempty he₀
    let hi := mkApp xs[41]! i
    let hReg ← withLocalDeclD `a (mkApp xs[21]! i) fun a =>
      withLocalDeclD `n (Lean.mkConst ``Nat) fun n => do
        let sigma := mkAppN (Lean.mkConst ``Sigma.mk [Level.param `w,Level.param `w'])
          #[xs[6]!,xs[21]!,i,a]
        mkLambdaFVars #[a,n] (mkApp2 xs[48]! sigma n)
    let args := initial ++ #[
      xs[33]!,xs[24]!,xs[25]!,xs[26]!,xs[27]!,xs[28]!,xs[29]!,i,
      xs[30]!,xs[31]!,xs[32]!,xs[35]!,xs[36]!,xs[37]!,xs[38]!,
      xs[42]!,xs[43]!,xs[39]!,xs[40]!,hi,U₀,p₀,hp₀,e₀,coord_i,hKer_i,hEta_i,
      xs[44]!,xs[45]!,xs[46]!,hReg,xs[49]!,xs[47]!,
      xs[50]!,hOpen,hFlat,vE,hvE,xs[51]!,xs[52]!,hEInt,hW,hBInt,hFrame]
    unless args.size == 68 do throwError "Original actual per-index B 68 argument count differs"
    let h := mkAppN (Lean.mkConst ``BiranII.OriginalSecondSelectedCentralVerticalHigherVanishing.actual_original_selected_central_vertical_higher_zero lv) args
    mkLambdaFVars #[i] h
  return p

private partial def buildAllInnerHigher
    (ty : Expr) (xs ls : Array Expr) : MetaM (Expr × Expr) := do
  if xs.size == 53 && ls.size == 46 then
    unless ty.isAppOfArity ``BiranII.OriginalCentralHigherJointComparison.SelectedCentralHigherJointComparison 9 do
      throwError "Original actual higher joint native tail differs"
    let args := ty.getAppArgs
    let t := mkAppN (Lean.mkConst ``BiranII.OriginalCentralInnerHigherZero.SelectedAllInnerHigherZero [Level.param `u,Level.param `w])
      #[args[2]!,args[4]!,args[7]!,args[8]!]
    return (t, ← actualAllInnerProof xs)
  match ty with
  | .forallE n d b bi =>
      withLocalDecl n bi d fun x => do
        let (t,p) ← buildAllInnerHigher (b.instantiate1 x) (xs.push x) ls
        return (.forallE n d (t.abstract #[x]) bi, .lam n d (p.abstract #[x]) bi)
  | .letE n d v b nd =>
      withLetDecl n d v (fun x => do
        let (t,p) ← buildAllInnerHigher (b.instantiate1 x) xs (ls.push x)
        return (.letE n d v (t.abstract #[x]) nd, .letE n d v (p.abstract #[x]) false))
  | .mdata _ b => buildAllInnerHigher b xs ls
  | _ => throwError "Original common higher native forall/let spine ended unexpectedly"

set_option maxRecDepth 4096 in
run_cmd do
  let c ← getConstInfo ``BiranII.OriginalSecondSelectedCentralFixedResidueHigherJointComparison.actual_original_second_selected_central_higher_joint_comparison_on_residue
  let g ← getConstInfo ``BiranII.OriginalSecondSelectedCentralFixedResidueSeamGammaRoster.actual_original_second_selected_fixed_residue_seam_Gamma_roster
  let u ← getConstInfo ``BiranII.OriginalSecondSelectedVerticalRosterFixedResidue.actual_original_second_selected_vertical_roster_integral_on_given_residue
  let b ← getConstInfo ``BiranII.OriginalSecondSelectedCentralVerticalHigherVanishing.actual_original_selected_central_vertical_higher_zero
  let f ← getConstInfo ``BiranII.NativeRationalPointFrameChoice.actual_native_rational_point_frame_choice
  unless c.levelParams == [`u,`w,`w'] && g.levelParams == c.levelParams &&
      u.levelParams == c.levelParams && b.levelParams == c.levelParams &&
      f.levelParams == [`u] do
    throwError "Actual original higher joint / B / Gamma / U / frame universe telescope differs"
  let (t,p) ← liftTermElabM do buildAllInnerHigher c.type #[] #[]
  unless !t.hasLooseBVars && !p.hasLooseBVars && !t.hasFVar && !p.hasFVar && !t.hasMVar && !p.hasMVar do
    throwError "Original all-inner exact actual higher proposition/application not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSecondSelectedCentralFixedResidueInnerHigherZero.actual_original_second_selected_central_inner_higher_zero_on_residue
    levelParams := c.levelParams, type := t, value := p })

end BiranII.OriginalSecondSelectedCentralFixedResidueInnerHigherZero
