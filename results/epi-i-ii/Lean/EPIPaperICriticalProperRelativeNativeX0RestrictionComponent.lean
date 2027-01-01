import EPIPaperICriticalProperRelativeTwistFrameModule

/-! Separate the two lightweight section readbacks entering the original
X₀ scalar comparison. The adjunction component is first explicitly read
as a section of the actual chartTwist. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalProperRelativeNativeX0RestrictionComponent
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeTwistFrameModule

set_option autoImplicit false
noncomputable section
universe u
variable (R : Type u) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev original_X0_restrict_unit_section (D : ℕ)
    (s : Γ(Twist R (D : ℤ), XZeroOpen R)) :
    Γ(chartTwist R D, (XZeroOpen R).ι ⁻¹ᵁ XZeroOpen R) :=
  (((restrictAdjunction (XZeroOpen R).ι).unit.app (Twist R (D : ℤ))).app (XZeroOpen R)).hom s

theorem original_X0_restrict_unit_section_in_actual_component (D : ℕ)
    (s : Γ(Twist R (D : ℤ), XZeroOpen R)) :
    let U := XZeroOpen R
    let T := U.ι ⁻¹ᵁ U
    let L := Twist R (D : ℤ)
    let j : U.ι ''ᵁ T ⟶ U := homOfLE (U.ι.image_preimage_le U)
    ((L.restrictAppIso U.ι T).hom).hom (original_X0_restrict_unit_section R D s) =
      (L.presheaf.map j.op).hom s := by
  let U := XZeroOpen R
  let i := U.ι
  let T := i ⁻¹ᵁ U
  let L := Twist R (D : ℤ)
  let j : i ''ᵁ T ⟶ U := homOfLE (i.image_preimage_le U)
  change (((restrictAdjunction i).unit.app L).app U).hom s = (L.presheaf.map j.op).hom s
  exact congrArg (fun a : Γ(L, U) ⟶ Γ(L, i ''ᵁ T) => a.hom s)
    (restrictAdjunction_unit_app_app i L U)

theorem original_X0_homogeneous_frame_coefficient_at_base {D : ℕ} (H : planeGrading R D) :
    xZeroCoordinateOn R D (le_rfl : XZeroOpen R ≤ XZeroOpen R)
      (((Twist R (D : ℤ)).presheaf.map (homOfLE (le_top : XZeroOpen R ≤ ⊤)).op).hom
        (Proj.toTwistingSheaf (planeGrading R) rfl ⊤ H)) = xZeroScalar R H := by
  let U := XZeroOpen R
  let L := Twist R (D : ℤ)
  let hU : U ≤ XZeroOpen R := le_rfl
  let s : Γ(L, U) := (L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
    (Proj.toTwistingSheaf (planeGrading R) rfl ⊤ H)
  let f : Γ(L, U) := xZeroFrame R D
  let r : Γ(PlaneProj R, U) := xZeroScalar R H
  let c := xZeroCoordinateOn R D hU
  have hs : s = r • f := restrict_homogeneous_eq_true_frame_smul R H
  have hf : c f = 1 := xZeroCoordinateOn_frame R D hU
  change c s = r
  exact (congrArg c hs).trans
    ((c.map_smul r f).trans
      ((congrArg (fun b : Γ(PlaneProj R, U) => r • b) hf).trans (mul_one r)))

end
end EPIPaperI.CriticalProperRelativeNativeX0RestrictionComponent
