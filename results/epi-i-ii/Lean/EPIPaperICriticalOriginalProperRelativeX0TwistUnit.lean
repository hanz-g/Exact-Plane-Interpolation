import EPIPaperICriticalNativeUnitPullbackStructural
import EPIPaperICriticalProperRelativeTwistUnitRestriction
import EPIPaperICriticalOriginalProperRelativeX0StructureTop

/-! Discharge the genuine relative left X₀ pullback-unit comparison
for the constructed full DVR family, via its native frame and actual
structure Γ comparison. No separate hX0 or assumed basis. -/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalOriginalProperRelativeX0TwistUnit

open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeTwistFrameModule
open EPIPaperI.CriticalProperRelativeTwistFrameMate
open EPIPaperI.CriticalProperRelativeTwistUnitRestriction
open EPIPaperI.CriticalNativeUnitPullbackStructural
open EPIPaperI.CriticalOriginalProperRelativeX0StructureTop
open EPIPaperI.CriticalProperRelativeGlue

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem app_iso_of_iso_coefficient {X Y : Scheme.{u}} (f : Y ⟶ X)
    {A B : X.Modules} (e : A ≅ B) (U : X.Opens)
    (hB : IsIso (((pullbackPushforwardAdjunction f).unit.app B).app U)) :
    IsIso (((pullbackPushforwardAdjunction f).unit.app A).app U) := by
  let adj := pullbackPushforwardAdjunction f
  let g := (Scheme.Modules.pullback f ⋙ Scheme.Modules.pushforward f).map e.hom
  have hg : IsIso g := by dsimp only [g]; infer_instance
  let _ : IsIso (g.app U) := (Scheme.Modules.Hom.isIso_iff_isIso_app.mp hg) U
  let _ : IsIso (e.hom.app U) := (Scheme.Modules.Hom.isIso_iff_isIso_app.mp
    (inferInstance : IsIso e.hom)) U
  let _ : IsIso ((adj.unit.app B).app U) := hB
  have hEq : (adj.unit.app A).app U ≫ g.app U =
      e.hom.app U ≫ (adj.unit.app B).app U := by
    have h : e.hom ≫ adj.unit.app B = adj.unit.app A ≫ g :=
      adj.unit.naturality e.hom
    simpa only [Scheme.Modules.Hom.comp_app] using
      congrArg (fun a : A ⟶ _ ↦ a.app U) h.symm
  let _ : IsIso ((adj.unit.app A).app U ≫ g.app U) := by
    rw [hEq]
    infer_instance
  exact IsIso.of_isIso_comp_right ((adj.unit.app A).app U) (g.app U)

theorem original_proper_relative_X0_twist_unit_isIso (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (D : ℕ) :
    IsIso (((pullbackPushforwardAdjunction (originalRelativeTwoOpenProjection p hp)).unit.app
      (Proj.twistingSheaf (planeGrading (Base k)) (D : ℤ))).app (XZeroOpen (Base k))) := by
  let π := originalRelativeTwoOpenProjection p hp
  let f := originalRelativeOpenFactor π
  let U := XZeroOpen (Base k)
  let L := Proj.twistingSheaf (planeGrading (Base k)) (D : ℤ)
  let O := nativeUnit (PlaneProj (Base k))
  let e : L.restrict U.ι ≅ O.restrict U.ι :=
    chartFrameIso (Base k) D ≪≫ (restrictUnitIso U.ι).symm
  have h0 : IsIso (((pullbackPushforwardAdjunction π).unit.app O).app U) :=
    nativeUnit_pullback_app_isIso π U (original_proper_relative_structural_app_X0_isIso p hp)
  have h1 : IsIso (((pullbackPushforwardAdjunction f).unit.app (O.restrict U.ι)).app ⊤) :=
    (original_X0_native_unit_app_isIso_iff_restricted π O).mp h0
  have h2 : IsIso (((pullbackPushforwardAdjunction f).unit.app (L.restrict U.ι)).app ⊤) :=
    app_iso_of_iso_coefficient f e ⊤ h1
  exact (original_X0_native_unit_app_isIso_iff_restricted π L).mpr h2

end
end EPIPaperI.CriticalOriginalProperRelativeX0TwistUnit
