import BiranIIOriginalSecondSelectedCentralFixedResidueHOneDimensionRawLiteralSchema
import BiranIIOriginalSecondSelectedCentralFixedResidueHigherJointComparison
import BiranIIOriginalSecondSelectedCentralFixedResidueInnerHigherZero
import BiranIIOriginalSecondSelectedStrictWeightedHigherVanishing
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! Actual same original central residue: all higher cohomology vanishes iff the same original base line's higher cohomology vanishes. Uses the strict old higher comparison and all actual inner higher vanishing, and the actual native higher joint equivalence. No HOne or base finiteness premise. -/
namespace BiranII.OriginalCentralHigherZeroIff
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeFiniteUnionComponentCohomology
open BiranII.OriginalSecondSelectedStrictWeightedHigherVanishing BiranII.OriginalCentralInnerHigherZero BiranII.OriginalCentralHigherJointComparison
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
attribute [local instance] nativeClosedIdealActualGround

def CentralHigherZeroIff {X Y : Scheme.{u}} (M : X.Modules) (D₀ : Y.Modules) : Prop :=
  ∀ n : ℕ, Subsingleton (Cohomology M (n+2)) ↔ Subsingleton (Cohomology D₀ (n+2))

theorem actual_native_central_higher_zero_iff
    (k : Type u) [Field k] {X : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k))
    {ι : Type w} [Finite ι] (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (M : X.Modules) {Y : Scheme.{u}} (D₀ : Y.Modules)
    (hOld : SelectedStrictHigherZeroIff ((Scheme.Modules.pullback I.subschemeι).obj M) D₀)
    (hInner : SelectedAllInnerHigherZero J M)
    (hJoint : SelectedCentralHigherJointComparison k rX I J M) :
    CentralHigherZeroIff M D₀ := by
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
  intro n
  obtain ⟨_hBij,E,_hRead⟩ := hJoint n
  constructor
  · intro hM
    apply (hOld n).mp
    refine ⟨fun a b => ?_⟩
    let z : ∀ i, Cohomology ((Scheme.Modules.pullback (J i).subschemeι).obj M) (n+2) :=
      fun _ => 0
    have hEq := E.symm.injective (hM.elim (E.symm (a,z)) (E.symm (b,z)))
    exact congrArg Prod.fst hEq
  · intro hBase
    have hO := (hOld n).mpr hBase
    exact ⟨fun a b => E.injective (Prod.ext (hO.elim (E a).1 (E b).1)
      (funext fun i => (hInner i n).elim ((E a).2 i) ((E b).2 i)))⟩

end
end BiranII.OriginalCentralHigherZeroIff

namespace BiranII.OriginalSecondSelectedCentralFixedResidueHigherZeroIff
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false

private theorem weakExists.{v} {T : Sort v} {P Q : T → Prop}
    (h : ∃ x, P x ∧ Q x) : ∃ x, P x := by
  obtain ⟨x,hP,_⟩ := h
  exact ⟨x,hP⟩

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

private def actualHigherApplication (xs tailArgs : Array Expr) : MetaM (Expr × Expr) := do
  unless xs.size == 54 && tailArgs.size == 10 do
    throwError "Original central higher native telescope/target argument count differs"
  let lv := [Level.param `u,Level.param `w,Level.param `w']
  let initial := (xs.toList.take 24).toArray
  let strongCommon := initial ++ #[
    xs[25]!,xs[26]!,xs[27]!,xs[28]!,xs[29]!,xs[30]!,xs[31]!,xs[32]!,xs[33]!,xs[34]!,xs[35]!,
    xs[36]!,xs[37]!,xs[38]!,xs[39]!,xs[40]!,xs[41]!,xs[42]!,xs[43]!,xs[44]!,
    xs[45]!,xs[46]!,xs[47]!,xs[48]!,xs[49]!,xs[50]!,xs[51]!,xs[52]!,xs[53]!]
  unless strongCommon.size == 53 do throwError "Original higher joint/all-inner common forall count differs"
  let hI := mkAppN (Lean.mkConst ``BiranII.OriginalSecondSelectedCentralFixedResidueInnerHigherZero.actual_original_second_selected_central_inner_higher_zero_on_residue lv) strongCommon
  let hJ := mkAppN (Lean.mkConst ``BiranII.OriginalSecondSelectedCentralFixedResidueHigherJointComparison.actual_original_second_selected_central_higher_joint_comparison_on_residue lv) strongCommon
  let hg ← weakGraph xs[48]!
  let oldArgs := initial ++ #[
    xs[24]!,xs[34]!,xs[35]!,xs[25]!,xs[26]!,xs[27]!,xs[28]!,xs[29]!,xs[30]!,xs[36]!,
    xs[37]!,xs[38]!,xs[39]!,xs[40]!,xs[41]!,xs[43]!,xs[44]!,
    xs[45]!,xs[46]!,xs[47]!,hg,xs[51]!,xs[52]!]
  unless oldArgs.size == 47 do throwError "Actual selected old higher native argument count differs"
  let hO := mkAppN (Lean.mkConst ``BiranII.OriginalSecondSelectedStrictWeightedHigherVanishing.actual_original_second_selected_strict_weighted_higher_zero_iff lv) oldArgs
  let d₀ := xs[43]!
  let y := xs[4]!
  let t := mkAppN (Lean.mkConst ``BiranII.OriginalCentralHigherZeroIff.CentralHigherZeroIff [Level.param `u])
    #[tailArgs[2]!,y,tailArgs[8]!,d₀]
  let p := mkAppN (Lean.mkConst ``BiranII.OriginalCentralHigherZeroIff.actual_native_central_higher_zero_iff
    [Level.param `u,Level.param `w]) ((tailArgs.toList.take 9).toArray ++ #[y,d₀,hO,hI,hJ])
  return (t,p)

private partial def buildOriginalHigher (ty : Expr) (xs : Array Expr) (nl : Nat) (dropped : Bool) : MetaM (Expr × Expr) := do
  match ty with
  | .forallE n d b bi =>
      withLocalDecl n bi d fun x => do
        if xs.size == 45 && !dropped then
          unless n == `hBase do throwError "Expected exactly the original HOne-only base finiteness binder"
          buildOriginalHigher (b.instantiate1 x) xs nl true
        else
          let (t,p) ← buildOriginalHigher (b.instantiate1 x) (xs.push x) nl dropped
          return (.forallE n d (t.abstract #[x]) bi, .lam n d (p.abstract #[x]) bi)
  | .letE n d v b nd =>
      withLetDecl n d v (fun x => do
        let (t,p) ← buildOriginalHigher (b.instantiate1 x) xs (nl+1) dropped
        return (.letE n d v (t.abstract #[x]) nd, .letE n d v (p.abstract #[x]) false))
  | .mdata _ b => buildOriginalHigher b xs nl dropped
  | _ =>
      unless xs.size == 54 && nl == 46 && dropped do throwError "Original central higher full forall/let spine differs"
      let tailName := ``BiranII.OriginalCentralHOneDimensionResult.LiteralStatement.LiteralCentralHOneDimensionResult
      unless ty.isAppOfArity tailName 10 do throwError "Original independent dimension schema tail differs"
      actualHigherApplication xs ty.getAppArgs

set_option maxRecDepth 4096 in
run_cmd do
  let .defnInfo a ← getConstInfo ``BiranII.OriginalSecondSelectedCentralFixedResidueHOneDimension.Literal.literal_actual_original_second_selected_central_HOne_dimension_on_residue_statement
    | throwError "Expected actual independent full original F schema"
  let o ← getConstInfo ``BiranII.OriginalSecondSelectedStrictWeightedHigherVanishing.actual_original_second_selected_strict_weighted_higher_zero_iff
  let i ← getConstInfo ``BiranII.OriginalSecondSelectedCentralFixedResidueInnerHigherZero.actual_original_second_selected_central_inner_higher_zero_on_residue
  let j ← getConstInfo ``BiranII.OriginalSecondSelectedCentralFixedResidueHigherJointComparison.actual_original_second_selected_central_higher_joint_comparison_on_residue
  let f ← getConstInfo ``BiranII.OriginalCentralHigherZeroIff.actual_native_central_higher_zero_iff
  unless a.levelParams == [`u,`w,`w'] && o.levelParams == a.levelParams &&
      i.levelParams == a.levelParams && j.levelParams == a.levelParams &&
      f.levelParams == [`u,`w] do
    throwError "Original central higher actual O/I/J/F native universes differ"
  let (t,p) ← liftTermElabM do
    let raw ← forallTelescope a.type fun xs _ => mkForallFVars xs (a.value.beta xs)
    buildOriginalHigher raw #[] 0 false
  unless !t.hasLooseBVars && !p.hasLooseBVars && !t.hasFVar && !p.hasFVar && !t.hasMVar && !p.hasMVar do
    throwError "Complete original family higher proposition/proof not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSecondSelectedCentralFixedResidueHigherZeroIff.actual_original_second_selected_central_higher_zero_iff_on_residue
    levelParams := a.levelParams, type := t, value := p })

end BiranII.OriginalSecondSelectedCentralFixedResidueHigherZeroIff
