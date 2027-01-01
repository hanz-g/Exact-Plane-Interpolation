import BiranIIOriginalSecondSelectedCentralFixedResidueSeamRowExactAligned
import BiranIIOriginalSecondSelectedCentralFixedResidueSeamHOneZeroAligned
import BiranIIOriginalSecondSelectedCentralFixedResidueSeamGammaDimensionsAligned
import Lean.Elab.Command
import Lean.Meta.AppBuilder

namespace BiranII.OriginalCentralSeamRowHOneData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeFiniteSchematicUnionLineRow BiranII.NativeSelectedClosedLineLinearEqualizer
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

def SelectedSeamRowHOneData
    (k : Type u) [Field k] {X : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k))
    {ι : Type w} [Finite ι] (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (M : X.Modules) (nV : ι → ℕ) : Prop :=
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
  (∃ hz : nativeUnionJointMap I J M ≫ nativeUnionDifferenceMap I J M = 0,
    (ShortComplex.mk (nativeUnionJointMap I J M) (nativeUnionDifferenceMap I J M) hz).ShortExact) ∧
  (∀ i, Subsingleton (Cohomology (nativeUnionSeam I J M i) 1)) ∧
  ∀ i, Module.Finite k (nativeClosedGlobalLine (I ⊔ J i) M) ∧
    Module.finrank k (nativeClosedGlobalLine (I ⊔ J i) M) = nV i+1

end
end BiranII.OriginalCentralSeamRowHOneData

namespace BiranII.OriginalSecondSelectedCentralFixedResidueSeamRowHOneData
open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false

private partial def withoutMetadata (e : Expr) : Expr :=
  match e with
  | .mdata _ b => withoutMetadata b
  | _ => e

/-- Combine the three aligned results without re-elaborating the original geometric application.
Each branch has the same full native forall/let spine; the final kernel declaration checks every
application. -/
private partial def combineAligned
    (rt zt gt rp zp gp : Expr) : Option (Expr × Expr × Nat × Nat) := do
  let rt := withoutMetadata rt
  let zt := withoutMetadata zt
  let gt := withoutMetadata gt
  match rt, zt, gt with
  | .forallE rn rd rb rbi, .forallE _ _ zb zbi, .forallE _ _ gb gbi =>
      unless rbi == zbi && rbi == gbi do none
      let (t,p,n,l) ← combineAligned rb zb gb
        (.app (rp.liftLooseBVars 0 1) (.bvar 0))
        (.app (zp.liftLooseBVars 0 1) (.bvar 0))
        (.app (gp.liftLooseBVars 0 1) (.bvar 0))
      pure (.forallE rn rd t rbi, .lam rn rd p rbi, n+1, l)
  | .letE rn rd rv rb rnd, .letE _ _ _ zb _, .letE _ _ _ gb _ =>
      let (t,p,n,l) ← combineAligned rb zb gb
        (rp.liftLooseBVars 0 1) (zp.liftLooseBVars 0 1) (gp.liftLooseBVars 0 1)
      pure (.letE rn rd rv t rnd, .letE rn rd rv p rnd, n, l+1)
  | _, _, _ =>
      unless rt.isAppOfArity ``BiranII.OriginalCentralSeamRowExactAligned.SelectedSeamRowExactAligned 10 &&
          zt.isAppOfArity ``BiranII.OriginalCentralSeamHOneZeroAligned.SelectedSeamHOneZeroAligned 10 &&
          gt.isAppOfArity ``BiranII.OriginalCentralSeamGammaDimensionsAligned.SelectedSeamGammaDimensionsAligned 10 do none
      let .const _ us := rt.getAppFn | none
      let target := mkAppN (Lean.mkConst ``BiranII.OriginalCentralSeamRowHOneData.SelectedSeamRowHOneData us) rt.getAppArgs
      let zg := mkApp2 (Lean.mkConst ``And) zt gt
      let pzg := mkApp4 (Lean.mkConst ``And.intro) zt gt zp gp
      pure (target, mkApp4 (Lean.mkConst ``And.intro) rt zg rp pzg, 0, 0)

set_option maxRecDepth 4096 in
run_cmd do
  let rn := ``BiranII.OriginalSecondSelectedCentralFixedResidueSeamRowExactAligned.actual_original_second_selected_central_seam_row_exact_aligned_on_residue
  let zn := ``BiranII.OriginalSecondSelectedCentralFixedResidueSeamHOneZeroAligned.actual_original_second_selected_central_seam_HOne_zero_aligned_on_residue
  let gn := ``BiranII.OriginalSecondSelectedCentralFixedResidueSeamGammaDimensionsAligned.actual_original_second_selected_central_seam_Gamma_dimensions_aligned_on_residue
  let r ← getConstInfo rn
  let z ← getConstInfo zn
  let g ← getConstInfo gn
  unless z.levelParams.length == r.levelParams.length &&
      g.levelParams.length == r.levelParams.length &&
      z.levelParams.all (fun n => r.levelParams.contains n) &&
      g.levelParams.all (fun n => r.levelParams.contains n) do
    throwError "Aligned original seam universes differ"
  let some (t,p,_,_) := combineAligned r.type z.type g.type
      (Lean.mkConst rn (r.levelParams.map Level.param))
      (Lean.mkConst zn (z.levelParams.map Level.param))
      (Lean.mkConst gn (g.levelParams.map Level.param))
    | throwError "Exact original aligned forall/let spine or native tail shape differs"
  unless !t.hasLooseBVars && !p.hasLooseBVars && !t.hasFVar && !p.hasFVar && !t.hasMVar && !p.hasMVar do
    throwError "Exact original assembled native seam proposition not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSecondSelectedCentralFixedResidueSeamRowHOneData.actual_original_second_selected_central_seam_row_HOne_data_on_residue
    levelParams := r.levelParams, type := t, value := p })

end BiranII.OriginalSecondSelectedCentralFixedResidueSeamRowHOneData
