import EPIPaperISexticOriginalCobleWActualFiniteFormACoordinate
import EPIActualRefinementCoefficientAffineCommonOpen
import EPIActualRefinementCoefficientStructuralScalar
import Mathlib.RingTheory.Localization.Away.Basic

/-! Read the actual horizontal form A and same K structural scalar
on the literal polynomial localization of the true original finite
W cell, through any actual common smaller open. Exact coefficients;
neither a new frame nor a new geometric point is chosen. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory Opposite
open EPI.ActualAffineRefinementCoefficientNaturality EPI.ActualAffineChartGlobalCoordinates
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev y := originalCobleDVRSecondActualEulerBaseProjection K
private abbrev Z := Proj.basicOpen (grade K) (coordZ K)
private abbrev H := ((K[X])[X])
private abbrev L (D : H K) := Localization.Away D

theorem original_coble_actual_W_finite_common_open_formA_coordinate
    (U V : (W K).Opens) (hV : V≤U)
    (e : U.toScheme ≅ Spec (CommRingCat.of (H K)))
    (he : e.inv≫U.ι=originalCobleDVRSecondActualEulerPolynomialCell K 1 0)
    (D : H K) (g : Spec (CommRingCat.of (L K D)) ⟶ V.toScheme)
    (h : g≫V.ι=(Spec.map (CommRingCat.ofHom (algebraMap (H K) (L K D)))≫e.inv)≫U.ι)
    (hU : U≤(y K)⁻¹ᵁ Z K)
    (T : (Proj (grade K)).Opens) (hZ : T≤Z K) (hT : V≤(y K)⁻¹ᵁ T) :
    actualRefinementCoefficient V g ((y K).appLE T V hT
      ((Proj (grade K)).presheaf.map (homOfLE hZ).op (originalCobleGammaFormA_Z_section K))) =
      algebraMap (H K) (L K D) (Polynomial.C ((Polynomial.X : K[X])^2)) := by
  let s := originalCobleGammaFormA_Z_section K
  let φ := actualRefinementCoefficient V g
  let ρ := algebraMap (H K) (L K D)
  have h₁ : (y K).appLE T V hT ((Proj (grade K)).presheaf.map (homOfLE hZ).op s)=
      (y K).appLE (Z K) V (hV.trans hU) s :=
    ConcreteCategory.congr_hom ((y K).map_appLE hT (homOfLE hZ).op) s
  have h₂ : (W K).presheaf.map (homOfLE hV).op ((y K).appLE (Z K) U hU s)=
      (y K).appLE (Z K) V (hV.trans hU) s :=
    ConcreteCategory.congr_hom ((y K).appLE_map hU (homOfLE hV).op) s
  have h₃ := actual_refinement_coefficient_affine_common_open U V hV e ρ g h
    ((y K).appLE (Z K) U hU s)
  have h₄ : actualRefinementCoefficient U e.inv ((y K).appLE (Z K) U hU s)=
      Polynomial.C ((Polynomial.X : K[X])^2) :=
    original_coble_actual_W_finite_formA_coordinate K U hU e he
  exact (congrArg φ h₁).trans ((congrArg φ h₂.symm).trans (h₃.trans (congrArg ρ h₄)))

theorem original_coble_actual_W_finite_common_open_structural_scalar
    (U V : (W K).Opens) (_hV : V≤U)
    (e : U.toScheme ≅ Spec (CommRingCat.of (H K)))
    (he : e.inv≫U.ι=originalCobleDVRSecondActualEulerPolynomialCell K 1 0)
    (D : H K) (g : Spec (CommRingCat.of (L K D)) ⟶ V.toScheme)
    (h : g≫V.ι=(Spec.map (CommRingCat.ofHom (algebraMap (H K) (L K D)))≫e.inv)≫U.ι) (c : K) :
    actualRefinementCoefficient V g ((originalCobleSecondWToK K (v K)).appLE ⊤ V le_top
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c)) =
      algebraMap (H K) (L K D) (algebraMap K (H K) c) := by
  let p := originalCobleSecondWToK K (v K)
  let ρ := algebraMap (H K) (L K D)
  let κ := algebraMap K (H K)
  have hK : (g≫V.ι)≫p=Spec.map (CommRingCat.ofHom (ρ.comp κ)) := by
    calc
      _ = ((Spec.map (CommRingCat.ofHom ρ)≫e.inv)≫U.ι)≫p := congrArg (·≫p) h
      _ = Spec.map (CommRingCat.ofHom ρ)≫((e.inv≫U.ι)≫p) := by simp only [Category.assoc]
      _ = Spec.map (CommRingCat.ofHom ρ)≫(originalCobleDVRSecondActualEulerPolynomialCell K 1 0≫p) :=
        congrArg (fun j => Spec.map (CommRingCat.ofHom ρ)≫(j≫p)) he
      _ = Spec.map (CommRingCat.ofHom ρ)≫Spec.map (CommRingCat.ofHom κ) :=
        congrArg (Spec.map (CommRingCat.ofHom ρ)≫·) (originalCobleDVRSecondActualEulerPolynomialCell_over_K K 1 0)
      _ = _ := (Spec.map_comp (CommRingCat.ofHom κ) (CommRingCat.ofHom ρ)).symm
  exact actual_refinement_coefficient_structural_scalar p V g (ρ.comp κ) hK c
end EPIPaperISexticProj.E0AlgebraicSpecialization
