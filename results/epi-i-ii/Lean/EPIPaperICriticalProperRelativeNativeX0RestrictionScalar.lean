import EPIPaperICriticalProperRelativeNativeX0RestrictionComponent

/-! The true open-restriction adjunction unit at original D₊X₀, in
the verified native coefficient frame. For the restriction of a
homogeneous section this is its original homogeneous fraction F/X₀ᴰ. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalProperRelativeNativeX0RestrictionScalar
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeTwistFrameModule
open EPIPaperI.CriticalProperRelativeNativeX0RestrictionComponent

set_option autoImplicit false
noncomputable section
universe u
variable (R : Type u) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem original_X0_restrict_unit_exact_coordinate (D : ℕ)
    (s : Γ(Twist R (D : ℤ), XZeroOpen R)) :
    (chartCoefficient R D).app ((XZeroOpen R).ι ⁻¹ᵁ XZeroOpen R)
      (((restrictAdjunction (XZeroOpen R).ι).unit.app (Twist R (D : ℤ))).app
        (XZeroOpen R) s) =
        ((XZeroOpen R).ι.app (XZeroOpen R)).hom (xZeroCoordinateOn R D le_rfl s) := by
  let U := XZeroOpen R
  let i := U.ι
  let T := i ⁻¹ᵁ U
  let L := Twist R (D : ℤ)
  let j : i ''ᵁ T ⟶ U := homOfLE (i.image_preimage_le U)
  let hU : U ≤ XZeroOpen R := le_rfl
  let hT : i ''ᵁ T ≤ XZeroOpen R := U.ι_image_le T
  let t : Γ(chartTwist R D, T) := original_X0_restrict_unit_section R D s
  let c (z : Γ(L, i ''ᵁ T)) : Γ(U.toScheme, T) :=
    ((i.appIso T).hom).hom (xZeroCoordinateOn R D hT z)
  have hres : ((L.restrictAppIso i T).hom).hom t = (L.presheaf.map j.op).hom s :=
    original_X0_restrict_unit_section_in_actual_component R D s
  have hmap : (PlaneProj R).presheaf.map j.op ≫ (i.appIso T).hom = i.app U := by
    rw [i.appIso_hom']
    exact (i.map_appLE (i.preimage_image_eq T).ge j.op).trans i.appLE_eq_app
  have hcoe : (chartCoefficient R D).app T t = c (((L.restrictAppIso i T).hom).hom t) :=
    chartCoefficient_app R D T t
  have hcoord : c ((L.presheaf.map j.op).hom s) =
      ((i.appIso T).hom).hom (((PlaneProj R).presheaf.map j.op).hom
        (xZeroCoordinateOn R D hU s)) :=
    congrArg ((i.appIso T).hom.hom) (xZeroCoordinateOn_restrict R D j hT hU s)
  have hmapval : ((i.appIso T).hom).hom (((PlaneProj R).presheaf.map j.op).hom
      (xZeroCoordinateOn R D hU s)) = (i.app U).hom (xZeroCoordinateOn R D hU s) :=
    congrArg (fun g : Γ(PlaneProj R, U) ⟶ Γ(U.toScheme, T) =>
      g.hom (xZeroCoordinateOn R D hU s)) hmap
  change (chartCoefficient R D).app T t = (i.app U).hom (xZeroCoordinateOn R D hU s)
  exact hcoe.trans ((congrArg c hres).trans (hcoord.trans hmapval))

theorem original_X0_restrict_unit_homogeneous_scalar {D : ℕ} (H : planeGrading R D) :
    (chartFrameIso R D).hom.app ((XZeroOpen R).ι ⁻¹ᵁ XZeroOpen R)
      (((restrictAdjunction (XZeroOpen R).ι).unit.app (Twist R (D : ℤ))).app
        (XZeroOpen R) ((Twist R (D : ℤ)).presheaf.map
          (homOfLE (le_top : XZeroOpen R ≤ ⊤)).op
          (Proj.toTwistingSheaf (planeGrading R) rfl ⊤ H))) =
        ((XZeroOpen R).ι.app (XZeroOpen R)).hom (xZeroScalar R H) := by
  let L := Twist R (D : ℤ)
  let U := XZeroOpen R
  let s : Γ(L,U) := L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
    (Proj.toTwistingSheaf (planeGrading R) rfl ⊤ H)
  have hs : xZeroCoordinateOn R D (le_rfl : U ≤ XZeroOpen R) s = xZeroScalar R H :=
    original_X0_homogeneous_frame_coefficient_at_base R H
  change (chartCoefficient R D).app (U.ι ⁻¹ᵁ U) (original_X0_restrict_unit_section R D s) = _
  exact (original_X0_restrict_unit_exact_coordinate R D s).trans
    (congrArg (U.ι.app U).hom hs)

end
end EPIPaperI.CriticalProperRelativeNativeX0RestrictionScalar
