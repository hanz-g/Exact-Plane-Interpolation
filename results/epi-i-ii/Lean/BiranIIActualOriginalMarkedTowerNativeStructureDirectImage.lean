import BiranIIActualOriginalMarkedTotalTransformIdealRoster
import BiranIINativeOfficialOrdinaryMarkedWeightedSections

/-! II Lemma 10.2: the actual composite blowdown of the original arbitrary
marked tower identifies the structure sheaf of the original plane with
its actual direct image. Use the checked native direct-image unit of
each actual smooth marked blowup, not a replacement plane model. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open BiranII.NativeIdealDirectImage BiranII.NativeOfficialOrdinaryMarkedWeightedSections
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem native_structure_app_bijective_iff
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    Function.Bijective ((nativeStructureDirectImage f).app U) ↔
      Function.Bijective (f.app U) := by
  have h : (fun s : Γ(Y,U) => (nativeStructureDirectImage f).app U s) =
      (fun s : Γ(Y,U) => f.app U s) :=
    funext (actual_native_structure_direct_image_app f U)
  change Function.Bijective (fun s : Γ(Y,U) => (nativeStructureDirectImage f).app U s) ↔
      Function.Bijective (fun s : Γ(Y,U) => f.app U s)
  rw [h]
  rfl

theorem actual_original_marked_tower_all_open_structure
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {n : ℕ}
    (T : OriginalMarkedPlaneTower k X π n) :
    ∀ U : (originalPlane k).Opens, IsIso ((originalMarkedTowerDown T).app U) := by
  classical
  induction T with
  | base =>
    intro U
    change IsIso (Scheme.Hom.app (𝟙 (originalPlane k) : originalPlane k ⟶ originalPlane k) U)
    rw [Scheme.Hom.id_app]
    exact CategoryTheory.IsIso.id (C := CommRingCat.{u}) Γ(originalPlane k,U)
  | @step Y π n r T m hp distinct ih =>
    intro U
    let g := originalMarkedTowerDown T
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let β := I.blowupToBase
    obtain ⟨_H,_E,_hRoster,hBasis⟩ := actual_original_finite_marked_tower_total_transforms T
    unfold OriginalTotalTransformBasisInput at hBasis
    let _ : IsProper π := hBasis.2.1
    let _ : SmoothOfRelativeDimension 2 π := hBasis.2.2.1
    have hβ : IsIso (nativeStructureDirectImage β) :=
      (actual_native_official_ordinary_marked_weighted_image_all π m hp distinct
        (fun _ => 0)).2.1
    let _ : IsIso ((nativeStructureDirectImage β).app (g ⁻¹ᵁ U)) :=
      Scheme.Modules.Hom.isIso_iff_isIso_app.mp hβ _
    have hβU : IsIso (β.app (g ⁻¹ᵁ U)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr
        ((native_structure_app_bijective_iff β (g ⁻¹ᵁ U)).mp
          (ConcreteCategory.bijective_of_isIso
            ((nativeStructureDirectImage β).app (g ⁻¹ᵁ U))))
    have hgU : IsIso (g.app U) := ih U
    change IsIso ((β ≫ g).app U)
    rw [Scheme.Hom.comp_app]
    exact IsIso.comp_isIso' hgU hβU

theorem actual_original_marked_tower_native_structure_direct_image
    {k : Type u} [Field k] {X : Scheme.{u}} {π : X ⟶ Spec (.of k)} {n : ℕ}
    (T : OriginalMarkedPlaneTower k X π n) :
    IsIso (nativeStructureDirectImage (originalMarkedTowerDown T)) := by
  let g := originalMarkedTowerDown T
  change IsIso (nativeStructureDirectImage g)
  refine Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun U => ?_
  let _ : IsIso (g.app U) := actual_original_marked_tower_all_open_structure T U
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ((native_structure_app_bijective_iff g U).mpr
      (ConcreteCategory.bijective_of_isIso (g.app U)))

end
end BiranII.JointOrdinary
