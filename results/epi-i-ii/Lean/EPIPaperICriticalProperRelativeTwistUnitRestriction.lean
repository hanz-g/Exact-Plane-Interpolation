import EPIPaperICriticalProperRelativeNativeMateCompositeUnit
import EPIPaperICriticalProperRelativeNativeCompositeUnitSection

/-! Native module-adjunction units restrict to the actual X₀ square.
The comparison concerns the precise original maps and is expressed as
an iff for IsIso, so no normalization of a chosen generator is needed. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalProperRelativeTwistUnitRestriction

open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeTwistFrameMate
open EPIPaperI.CriticalProperRelativeNativeCompositeUnitSection

set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Y : Scheme.{u}} (π : Y ⟶ PlaneProj R)

private theorem iso_comp_right_iff {C : Type*} [Category C] {A B D : C} (f : A ⟶ B)
    (g : B ⟶ D) [IsIso g] : IsIso (f ≫ g) ↔ IsIso f :=
  ⟨fun h ↦ by
    let _ : IsIso (f ≫ g) := h
    exact IsIso.of_isIso_comp_right f g,
  fun h ↦ IsIso.comp_isIso' h (inferInstance : IsIso g)⟩

/-- Equality of the two actual composite units after the same mates. -/
theorem actual_X0_composite_units (L : (PlaneProj R).Modules) :
    (upstairsAdj π).unit.app L ≫ (upstairsRight π).map
      ((originalRelativeOpenPullbackComparison π).hom.app L) =
    (baseAdj π).unit.app L ≫ (originalRelativeOpenRightComparison π).hom.app _ :=
  EPIPaperI.CriticalProperRelativeNativeMateCompositeUnit.actual_X0_composite_units π L

/-- On the original X₀ preimage, the actual unit component is an iso
iff the unit of the actual restricted projection is an iso on top. -/
theorem original_X0_native_unit_app_isIso_iff_restricted
    (L : (PlaneProj R).Modules) :
    IsIso (((pullbackPushforwardAdjunction π).unit.app L).app (XZeroOpen R)) ↔
      IsIso (((pullbackPushforwardAdjunction (originalRelativeOpenFactor π)).unit.app
        (L.restrict (XZeroOpen R).ι)).app ⊤) := by
  let U := XZeroOpen R
  let i := U.ι
  let f := originalRelativeOpenFactor π
  let N := (Scheme.Modules.pullback f).obj (L.restrict i)
  let A := upstairsAdj π
  let B := baseAdj π
  let b := (upstairsRight π).map ((originalRelativeOpenPullbackComparison π).hom.app L)
  let r := (originalRelativeOpenRightComparison π).hom.app N
  have hb : IsIso b := by dsimp only [b]; infer_instance
  have hr : IsIso r := by dsimp only [r]; infer_instance
  let _ : IsIso (b.app U) := (Scheme.Modules.Hom.isIso_iff_isIso_app.mp hb) U
  let _ : IsIso (r.app U) := (Scheme.Modules.Hom.isIso_iff_isIso_app.mp hr) U
  have hEq : (A.unit.app L).app U ≫ b.app U = (B.unit.app L).app U ≫ r.app U := by
    let L₀ := (𝟭 (PlaneProj R).Modules).obj L
    have h : A.unit.app L ≫ b = B.unit.app L ≫ r :=
      actual_X0_composite_units π L
    exact (Scheme.Modules.Hom.comp_app (U := U) (A.unit.app L) b).symm.trans
      ((congrArg (fun e : L₀ ⟶ (upstairsRight π).obj N => e.app U) h).trans
        (Scheme.Modules.Hom.comp_app (U := U) (B.unit.app L) r))
  have hAB : IsIso ((A.unit.app L).app U) ↔ IsIso ((B.unit.app L).app U) :=
    (iso_comp_right_iff ((A.unit.app L).app U) (b.app U)).symm.trans
      ((Eq.to_iff (congrArg (fun e ↦ IsIso e) hEq)).trans
        (iso_comp_right_iff ((B.unit.app L).app U) (r.app U)))
  have hT : i ⁻¹ᵁ U = ⊤ :=
    (congrArg (fun V₀ : (PlaneProj R).Opens => i ⁻¹ᵁ V₀)
      (Scheme.Opens.opensRange_ι U)).symm.trans (Scheme.Hom.preimage_opensRange i)
  have hβ :
      IsIso (((pullbackPushforwardAdjunction f).unit.app (L.restrict i)).app (i ⁻¹ᵁ U)) ↔
      IsIso (((pullbackPushforwardAdjunction f).unit.app (L.restrict i)).app ⊤) :=
    Eq.to_iff (congrArg (fun W₀ : U.toScheme.Opens =>
      IsIso (((pullbackPushforwardAdjunction f).unit.app (L.restrict i)).app W₀)) hT)
  exact (original_X0_upstairs_composite_unit_isIso_iff π L).symm.trans
    (hAB.trans ((original_X0_base_composite_unit_isIso_iff π L).trans hβ))

end
end EPIPaperI.CriticalProperRelativeTwistUnitRestriction
