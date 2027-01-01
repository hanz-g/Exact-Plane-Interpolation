import BiranIIOriginalSecondSelectedCentralFixedResidueInnerHOneFiniteAt
import BiranIIOriginalSecondSelectedVerticalRosterFixedResidue
import Lean.Elab.Command
import Lean.Meta.AppBuilder

namespace BiranII.OriginalCentralInnerHOneFinite
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

def SelectedInnerHOneFinite (k : Type u) [Field k] {X : Scheme.{u}}
    (rX : X ⟶ Spec (CommRingCat.of k)) {ι : Type w} (J : ι → X.IdealSheafData)
    (M : X.Modules) : Prop :=
  ∀ i, let _ : (J i).subscheme.Over (Spec (CommRingCat.of k)) := ⟨(J i).subschemeι ≫ rX⟩
    Module.Finite k (Cohomology ((Scheme.Modules.pullback (J i).subschemeι).obj M) 1)

end
end BiranII.OriginalCentralInnerHOneFinite

namespace BiranII.OriginalSecondSelectedCentralFixedResidueInnerHOneFinite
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

/-- All remaining inputs of the actual one-index I2 are discharged on the
    very same original alpha and geometry: the native frame from the actual
    original seam Gamma roster, and every vE/hvE from the actual given-alpha U
    theorem. I2's exact 53 common forall and 46 let binders precede its six
    internal arguments. Use only explicit native theorem applications. -/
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
    let (hvE,_) ← explicitAnd hVE
    let args := xs ++ #[hFrame,hOpen,hFlat,i,vE,hvE]
    unless args.size == 59 do throwError "Original actual I2 internal argument count differs"
    let p := mkAppN (Lean.mkConst ``BiranII.OriginalSecondSelectedCentralFixedResidueInnerHOneFiniteAt.actual_original_second_selected_central_inner_HOne_finite_at_on_residue lv) args
    mkLambdaFVars #[i] p
  return p

private partial def dropForalls (n : Nat) (ty : Expr) : Option Expr := do
  if n == 0 then return ty
  match ty with
  | .forallE _ _ b _ => dropForalls (n-1) b
  | .mdata _ b => dropForalls n b
  | _ => none

private partial def buildAllInner (ty : Expr) (xs ls : Array Expr) : MetaM (Expr × Expr) := do
  if xs.size == 53 && ls.size == 46 then
    let some tail := dropForalls 6 ty | throwError "Original I2 six internal forall binders differ"
    unless tail.isAppOfArity ``BiranII.OriginalCentralInnerHOneFiniteAt.SelectedInnerHOneFiniteAt 8 do
      throwError "Original actual I2 per-mark finite tail differs"
    let t := mkAppN (Lean.mkConst ``BiranII.OriginalCentralInnerHOneFinite.SelectedInnerHOneFinite [Level.param `u,Level.param `w])
      #[xs[0]!,xs[2]!,ls[40]!,ls[45]!,xs[6]!,ls[43]!,ls[44]!]
    return (t, ← actualAllInnerProof xs)
  match ty with
  | .forallE n d b bi =>
      withLocalDecl n bi d fun x => do
        let (t,p) ← buildAllInner (b.instantiate1 x) (xs.push x) ls
        return (.forallE n d (t.abstract #[x]) bi, .lam n d (p.abstract #[x]) bi)
  | .letE n d v b nd =>
      withLetDecl n d v (fun x => do
        let (t,p) ← buildAllInner (b.instantiate1 x) xs (ls.push x)
        return (.letE n d v (t.abstract #[x]) nd, .letE n d v (p.abstract #[x]) false))
  | .mdata _ b => buildAllInner b xs ls
  | _ => throwError "Original common I native forall/let spine ended unexpectedly"

set_option maxRecDepth 4096 in
run_cmd do
  let c ← getConstInfo ``BiranII.OriginalSecondSelectedCentralFixedResidueInnerHOneFiniteAt.actual_original_second_selected_central_inner_HOne_finite_at_on_residue
  let g ← getConstInfo ``BiranII.OriginalSecondSelectedCentralFixedResidueSeamGammaRoster.actual_original_second_selected_fixed_residue_seam_Gamma_roster
  let u ← getConstInfo ``BiranII.OriginalSecondSelectedVerticalRosterFixedResidue.actual_original_second_selected_vertical_roster_integral_on_given_residue
  unless c.levelParams == [`u,`w,`w'] &&
      g.levelParams == c.levelParams && u.levelParams == c.levelParams do
    throwError "Actual I2 / original Gamma / U universe telescope differs"
  let (t,p) ← liftTermElabM do buildAllInner c.type #[] #[]
  unless !t.hasLooseBVars && !p.hasLooseBVars && !t.hasFVar && !p.hasFVar && !t.hasMVar && !p.hasMVar do
    throwError "Original all-inner exact actual finite proposition/application not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSecondSelectedCentralFixedResidueInnerHOneFinite.actual_original_second_selected_central_inner_HOne_finite_on_residue
    levelParams := c.levelParams, type := t, value := p })

end BiranII.OriginalSecondSelectedCentralFixedResidueInnerHOneFinite
