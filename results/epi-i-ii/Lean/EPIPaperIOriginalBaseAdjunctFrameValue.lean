import EPIPaperIOriginalX0BaseFrameModule

/-! On the specified X₀ open, evaluate chartCoefficient on x₀Frame using the adjunction unit.
The target value is one. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalBaseAdjunctFrameValue

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame
open EPIPaperI.OriginalX0BaseFrameCoefficient EPIPaperI.OriginalX0BaseFrameModule

set_option autoImplicit false
noncomputable section

universe u
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem baseFrame_unit_value (D : ℕ) :
    let U := originalOpen K
    let T : U.toScheme.Opens := U.ι ⁻¹ᵁ U
    let L : (originalPlane K).Modules := Proj.twistingSheaf (grade K) (D : ℤ)
    (chartCoefficient K D).app T
        (((restrictAdjunction U.ι).unit.app L).app U (x₀Frame K D)) =
      (1 : Γ(U.toScheme, T)) := by
  let U := originalOpen K
  let T : U.toScheme.Opens := U.ι ⁻¹ᵁ U
  let L : (originalPlane K).Modules := Proj.twistingSheaf (grade K) (D : ℤ)
  let s : Γ(L, U) := x₀Frame K D
  let t : Γ(L.restrict U.ι, T) := ((restrictAdjunction U.ι).unit.app L).app U s
  let E := L.restrictAppIso U.ι T
  let j₀ : U.ι ''ᵁ T ⟶ U := homOfLE (U.ι.image_preimage_le U)
  let j₁ : U.ι ''ᵁ T ⟶ U := homOfLE (U.ι_image_le T)
  have hunit : ((restrictAdjunction U.ι).unit.app L).app U = L.presheaf.map j₀.op :=
    restrictAdjunction_unit_app_app U.ι L U
  have hread : E.hom t = L.presheaf.map j₁.op s := by
    have hid : E.hom t = t := rfl
    exact hid.trans ((ConcreteCategory.congr_hom hunit s).trans
      (congrArg (fun j : U.ι ''ᵁ T ⟶ U ↦ L.presheaf.map j.op s) (Subsingleton.elim j₀ j₁)))
  have hframe : coefficientLin K D (U.ι_image_le T) (L.presheaf.map j₁.op s) = 1 :=
    coefficientLin_frame K D (U.ι_image_le T)
  change (chartCoefficient K D).app T t = (1 : Γ(U.toScheme, T))
  exact (chartCoefficient_app K D T t).trans
    ((congrArg (fun w : Γ(L, U.ι ''ᵁ T) ↦
      (U.ι.appIso T).hom.hom (coefficientLin K D (U.ι_image_le T) w)) hread).trans
      ((congrArg (U.ι.appIso T).hom.hom hframe).trans (map_one (U.ι.appIso T).hom.hom)))

end
end EPIPaperI.OriginalBaseAdjunctFrameValue
