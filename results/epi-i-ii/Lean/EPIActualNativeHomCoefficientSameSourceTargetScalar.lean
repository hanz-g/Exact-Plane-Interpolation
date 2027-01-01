import EPIActualNativeAmbientFrameRatioUnit

/-! Compare the two genuine native Hom coefficients when the source
frame is literally the same and the target is calibrated by a
prescribed scalar. The scalar is automatically a unit, and both
claims concern precisely that scalar, not an existential transition. -/
noncomputable section
namespace EPI.ActualNativeAmbientHomCoefficientOverlap
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem actual_native_ambient_Hom_coefficient_same_source_calibrated_target
    {X : Scheme.{u}} {A B : X.Modules} (m : A ⟶ B) (U : X.Opens)
    (a a' : O U.toScheme ≅ A.restrict U.ι) (b b' : O U.toScheme ≅ B.restrict U.ι)
    (k : Γ(X,U)) (ha : a=a')
    (hb : ambientCompatibleFrameSection B U b=k • ambientCompatibleFrameSection B U b') :
    ambientNativeHomFrameCoefficient m U a' b' = ambientNativeHomFrameCoefficient m U a b*k ∧ IsUnit k := by
  refine ⟨?_,actual_native_ambient_frame_ratio_isUnit B U b b' k hb⟩
  let s := ambientCompatibleFrameSection B U b'
  have h₀ := actual_native_ambient_Hom_frame_value m U a b
  have h₁ := actual_native_ambient_Hom_frame_value m U a' b'
  have hEq : ambientNativeHomFrameCoefficient m U a' b' • s =
      (ambientNativeHomFrameCoefficient m U a b * k) • s :=
    h₁.symm.trans ((congrArg (m.app U).hom
      (congrArg (ambientCompatibleFrameSection A U) ha.symm)).trans
        (h₀.trans ((congrArg (ambientNativeHomFrameCoefficient m U a b • ·) hb).trans (smul_smul _ _ _))))
  let ι : U ⟶ U := homOfLE le_rfl
  have hι : ι=𝟙 U := Subsingleton.elim _ _
  have hRes : B.presheaf.map ι.op s=s := by
    rw [hι,op_id]
    exact ConcreteCategory.congr_hom (B.presheaf.map_id (op U)) s
  apply (ambientCompatibleFrameSection_bijective B U b' U le_rfl).injective
  change _ • B.presheaf.map ι.op s = _ • B.presheaf.map ι.op s
  rw [hRes]
  exact hEq

end EPI.ActualNativeAmbientHomCoefficientOverlap
