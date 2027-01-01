import BiranIIOriginalSecondSelectedCentralFixedResidueInnerHOneFiniteAtRawLiteralSchema
import Lean.Elab.Command
import Lean.Meta.AppBuilder

namespace BiranII.OriginalCentralInnerHOneFiniteAt
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

def SelectedInnerHOneFiniteAt (k : Type u) [Field k] {X : Scheme.{u}}
    (rX : X ⟶ Spec (CommRingCat.of k)) {ι : Type w} (J : ι → X.IdealSheafData)
    (M : X.Modules) (i : ι) : Prop :=
  let _ : (J i).subscheme.Over (Spec (CommRingCat.of k)) := ⟨(J i).subschemeι ≫ rX⟩
  Module.Finite k (Cohomology ((Scheme.Modules.pullback (J i).subschemeι).obj M) 1)

end
end BiranII.OriginalCentralInnerHOneFiniteAt

namespace BiranII.OriginalSecondSelectedCentralFixedResidueInnerHOneFiniteAt
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false

private def explicitChoose (h : Expr) : MetaM (Expr × Expr) := do
  let t ← whnf (← inferType h)
  unless t.isAppOfArity ``Exists 2 do throwError "Expected actual local existence witness"
  let .const _ us := t.getAppFn | throwError "Expected local Exists head"
  let a := t.getAppArgs
  return (mkApp3 (Lean.mkConst ``Classical.choose us) a[0]! a[1]! h,
    mkApp3 (Lean.mkConst ``Classical.choose_spec us) a[0]! a[1]! h)

private def explicitAnd (h : Expr) : MetaM (Expr × Expr) := do
  let t ← whnf (← inferType h)
  unless t.isAppOfArity ``And 2 do throwError "Expected actual local witness conjunction"
  let a := t.getAppArgs
  return (mkApp3 (Lean.mkConst ``And.left) a[0]! a[1]! h,
    mkApp3 (Lean.mkConst ``And.right) a[0]! a[1]! h)

private def explicitNonempty (h : Expr) : MetaM Expr := do
  let t ← whnf (← inferType h)
  unless t.isAppOfArity ``Nonempty 1 do throwError "Expected actual local nonempty line isomorphism"
  let .const _ us := t.getAppFn | throwError "Expected local Nonempty head"
  return mkApp2 (Lean.mkConst ``Classical.choice us) t.getAppArgs[0]! h

/-- The exact argument order was independently read from the actual I1 and
    I2 raw native telescopes. No typeclass search or giant source application.
    Select just the original coordinate and frame witnesses at the given i. -/
private def nativeI1Application (xs : Array Expr) : MetaM Expr := do
  unless xs.size == 59 do throwError "I2 original native forall count differs"
  let i := xs[56]!
  let (coord,hCoord) ← explicitChoose (mkApp xs[34]! i)
  let (hKer,hEta) ← explicitAnd hCoord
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
  let initial := (xs.toList.take 24).toArray
  let args := initial ++ #[
    xs[33]!,xs[24]!,xs[25]!,xs[26]!,xs[27]!,xs[28]!,xs[29]!,i,
    xs[30]!,xs[31]!,xs[32]!,xs[35]!,xs[36]!,xs[37]!,xs[38]!,
    xs[42]!,xs[43]!,xs[39]!,xs[40]!,hi,U₀,p₀,hp₀,e₀,coord,hKer,hEta,
    xs[44]!,xs[45]!,xs[46]!,hReg,xs[49]!,xs[47]!,
    xs[50]!,xs[54]!,xs[55]!,xs[57]!,xs[58]!,xs[51]!,xs[52]!,xs[53]!]
  unless args.size == 65 do throwError "Actual I1 exact native application argument count differs"
  return mkAppN (Lean.mkConst ``BiranII.OriginalSecondSelectedCentralVerticalGammaHOneFiniteProjection.actual_original_selected_central_vertical_gamma_HOne_finite
    [Level.param `u,Level.param `w,Level.param `w']) args

private partial def buildProof (ty : Expr) (xs : Array Expr) (nl : Nat) : MetaM (Expr × Expr) := do
  match ty with
  | .forallE n d b bi =>
      withLocalDecl n bi d fun x => do
        let (t,p) ← buildProof (b.instantiate1 x) (xs.push x) nl
        return (.forallE n d (t.abstract #[x]) bi, .lam n d (p.abstract #[x]) bi)
  | .letE n d v b nd =>
      withLetDecl n d v (fun x => do
        let (t,p) ← buildProof (b.instantiate1 x) xs (nl+1)
        return (.letE n d v (t.abstract #[x]) nd, .letE n d v (p.abstract #[x]) false))
  | .mdata _ b => buildProof b xs nl
  | _ =>
      unless xs.size == 59 && nl == 46 do
        throwError "Original I2 exact forall/let spine differs"
      let tailName := ``BiranII.OriginalCentralInnerHOneFiniteAt.LiteralStatement.LiteralSelectedInnerHOneFiniteAt
      unless ty.isAppOfArity tailName 8 do throwError "Original I2 exact native eight-argument tail differs"
      let .const _ us := ty.getAppFn | throwError "Expected I2 native raw predicate head"
      let target := mkAppN (Lean.mkConst ``BiranII.OriginalCentralInnerHOneFiniteAt.SelectedInnerHOneFiniteAt us) ty.getAppArgs
      return (target, ← nativeI1Application xs)

set_option maxRecDepth 4096 in
run_cmd do
  let .defnInfo a ← getConstInfo ``BiranII.OriginalSecondSelectedCentralFixedResidueInnerHOneFiniteAt.Literal.literal_actual_original_second_selected_central_inner_HOne_finite_at_on_residue_statement
    | throwError "Expected actual exact original I2 independent schema"
  let h ← getConstInfo ``BiranII.OriginalSecondSelectedCentralVerticalGammaHOneFiniteProjection.actual_original_selected_central_vertical_gamma_HOne_finite
  let f ← getConstInfo ``BiranII.NativeRationalPointFrameChoice.actual_native_rational_point_frame_choice
  unless a.levelParams == [`u,`w,`w'] && h.levelParams == a.levelParams && f.levelParams == [`u] do
    throwError "Unexpected universe parameters in the cohomology or frame declarations"
  let (t,p) ← liftTermElabM do
    let raw ← forallTelescope a.type fun xs _ => mkForallFVars xs (a.value.beta xs)
    buildProof raw #[] 0
  unless !t.hasLooseBVars && !p.hasLooseBVars && !t.hasFVar && !p.hasFVar && !t.hasMVar && !p.hasMVar do
    throwError "Exact original I2 raw type/application not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSecondSelectedCentralFixedResidueInnerHOneFiniteAt.actual_original_second_selected_central_inner_HOne_finite_at_on_residue
    levelParams := a.levelParams, type := t, value := p })

end BiranII.OriginalSecondSelectedCentralFixedResidueInnerHOneFiniteAt
