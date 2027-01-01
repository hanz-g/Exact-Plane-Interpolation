import EPIPaperICriticalOriginalProperRelativeWeightedClosedHomogeneousScalar
import EPIPaperICriticalOriginalProperRelativeWeightedClosedFrameUnitAtX0
import EPIPaperICriticalProperRelativeNativeX0RestrictionScalar
import EPIPaperICriticalOriginalProperWeightedClosedAdjunctionComponents

/-! Evaluate the actual native weighted closed mate on the original
homogeneous section at X₀. The exact closed native unit here is the
genuine i-unit on the actual restriction of the proper π-unit. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperI.CriticalOriginalProperRelativeWeightedHomogeneousNativeUnitX0
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeTwistFrameModule
open EPIPaperI.CriticalProperRelativeNativeX0RestrictionScalar
open EPIPaperI.CriticalProperRelativeNativePulledFrameCoordinate
open EPIPaperI.CriticalNativeUnitPullbackStructural
open EPIPaperI.CriticalProperRelativeGlue
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedNativeClosedFrameMate
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedHomogeneousScalar
open EPIPaperI.CriticalProperRelativeNativeX0RestrictionComponent
open EPIPaperI.CriticalOriginalProperWeightedClosedAdjunctionComponents

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

def actual_X0_homogeneous_restriction {D : ℕ} (H : planeGrading (Base k) D) :
    Γ(Twist (Base k) (D : ℤ), XZeroOpen (Base k)) :=
  (Twist (Base k) (D : ℤ)).presheaf.map (homOfLE (le_top : XZeroOpen (Base k) ≤ ⊤)).op
    (Proj.toTwistingSheaf (planeGrading (Base k)) rfl ⊤ H)

private theorem additive_iso_apply_zero_iff {A B : AddCommGrpCat.{u}} (e : A ⟶ B)
    [IsIso e] (a : A) : e.hom a = 0 ↔ a = 0 :=
  ⟨fun h => (ConcreteCategory.bijective_of_isIso e).injective (h.trans (map_zero e.hom).symm),
    fun h => (congrArg e.hom h).trans (map_zero e.hom)⟩

theorem actual_original_closed_unit_of_homogeneous_X0_zero_iff (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)
    {D : ℕ} (H : planeGrading (Base k) D) :
    let π := originalRelativeTwoOpenProjection p hp
    let J := actualWeightedOnProperRelative p hp n
    let L := Twist (Base k) (D : ℤ)
    let M := (Scheme.Modules.pullback π).obj L
    let U := XZeroOpen (Base k)
    (((pullbackPushforwardAdjunction J.subschemeι).unit.app M).app (π ⁻¹ᵁ U)
      (((pullbackPushforwardAdjunction π).unit.app L).app U
        (actual_X0_homogeneous_restriction H)) = 0) ↔
      TauCeti.dehomogenize (R := Base k) (0 : Fin 3) H.val ∈ ∏ j : Fin 10, (mark p j) ^ n j := by
  let π := originalRelativeTwoOpenProjection p hp
  let J := actualWeightedOnProperRelative p hp n
  let i := J.subschemeι
  let Z := J.subscheme
  let U := XZeroOpen (Base k)
  let L := Twist (Base k) (D : ℤ)
  let M := (Scheme.Modules.pullback π).obj L
  let T := U.ι ⁻¹ᵁ U
  let f := original_weighted_closed_factors_to_X0 p hp n
  let N := nativeUnit Z
  let s := actual_X0_homogeneous_restriction H
  let t : Γ(chartTwist (Base k) D, T) := original_X0_restrict_unit_section (Base k) D s
  let A := actualClosedAdj p hp n
  let B := nativeClosedBaseAdj p hp n
  let e := (actual_proper_closed_twist_frame p hp n D).hom.app (i ⁻¹ᵁ (π ⁻¹ᵁ U))
  let R := (actual_closed_right_comparison p hp n).hom.app N
  let a := ((A.unit.app L).app U).hom s
  let b := ((B.unit.app L).app U).hom s
  have hA : a = ((pullbackPushforwardAdjunction i).unit.app M).app (π ⁻¹ᵁ U)
      (((pullbackPushforwardAdjunction π).unit.app L).app U s) :=
    actual_weighted_closed_upstairs_composite_app_X0 p hp n L s
  have hB : b = (((pullbackPushforwardAdjunction f).unit.app (chartTwist (Base k) D)).app T).hom t :=
    actual_weighted_closed_base_composite_app_X0 p hp n D s
  have hx : (chartFrameIso (Base k) D).hom.app T t = (U.ι.app U).hom (xZeroScalar (Base k) H) :=
    original_X0_restrict_unit_homogeneous_scalar (Base k) H
  let F₀ := (f.app T).hom ((U.ι.app U).hom (xZeroScalar (Base k) H))
  let c := (original_X0_native_pulled_frame f D).hom.app (f ⁻¹ᵁ T)
  have hF : c.hom b = F₀ :=
    (congrArg c.hom hB).trans
      ((original_X0_native_pulled_frame_unit_value f D T t).trans (congrArg (f.app T).hom hx))
  have hmate : e.hom a = (R.app U).hom (c.hom b) :=
    actual_proper_closed_twist_frame_unit_app_X0 p hp n D s
  have hvalue : e.hom a = (R.app U).hom F₀ :=
    hmate.trans (congrArg (R.app U).hom hF)
  have hza : a = 0 ↔ F₀ = 0 := by
    let _ : IsIso e := (Scheme.Modules.Hom.isIso_iff_isIso_app.mp
      (Iso.isIso_hom (actual_proper_closed_twist_frame p hp n D))) (i ⁻¹ᵁ (π ⁻¹ᵁ U))
    let _ : IsIso (R.app U) := (Scheme.Modules.Hom.isIso_iff_isIso_app.mp
      (Iso.isIso_hom ((actual_closed_right_comparison p hp n).app N))) U
    exact (additive_iso_apply_zero_iff e a).symm.trans
      ((Eq.to_iff (congrArg (fun y => y = 0) hvalue)).trans (additive_iso_apply_zero_iff (R.app U) F₀))
  let r : (⊤ : Z.Opens) ⟶ f ⁻¹ᵁ T := homOfLE (original_closed_X0_factor_preimage_top p hp n).ge
  have hr : r = eqToHom (original_closed_X0_factor_preimage_top p hp n).symm := Subsingleton.elim _ _
  let _ : IsIso (N.presheaf.map r.op) := by
    rw [hr, eqToHom_op]
    exact Functor.map_isIso _ _
  have hF₀ : (N.presheaf.map r.op).hom F₀ = actual_original_closed_homogeneous_scalar p hp n H :=
    rfl
  change ((pullbackPushforwardAdjunction i).unit.app M).app (π ⁻¹ᵁ U)
      (((pullbackPushforwardAdjunction π).unit.app L).app U s) = 0 ↔ _
  rw [← hA]
  exact hza.trans ((additive_iso_apply_zero_iff (N.presheaf.map r.op) F₀).symm.trans
    ((Eq.to_iff (congrArg (fun y => y = 0) hF₀)).trans
      (actual_original_closed_homogeneous_scalar_zero_iff_mark_product p hp n H)))

end
end EPIPaperI.CriticalOriginalProperRelativeWeightedHomogeneousNativeUnitX0
