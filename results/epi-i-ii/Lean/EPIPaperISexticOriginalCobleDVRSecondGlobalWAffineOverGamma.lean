import EPIPaperISexticOriginalCobleDVRSecondGlobalExceptionalOverGamma

/-! The native exceptional scheme over every actual affine chart is
the pullback of the global second exceptional scheme along the same
original Gamma affine chart. Only previously verified Rees and centre
arrows occur in the square. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U

private theorem affineRees_chart_cartesian_over_Spec (U : (F K v).affineOpens) :
    IsPullback (originalCobleDVRSecondGlobalReesChart K v U) (reesProjToBaseSpec (J K v U))
      (originalCobleDVRSecondGlobalProjection K v) U.property.fromSpec := by
  let X := OriginalCobleDVRSecondNativeAffineRees K v U
  let ψ := reesProjToBaseSpec (J K v U)
  let e := U.property.isoSpec
  let a := originalCobleDVRSecondGlobalReesChart K v U
  let π := originalCobleDVRSecondGlobalProjection K v
  have h₀ : IsPullback (𝟙 X) ψ (ψ ≫ e.inv) e.inv :=
    IsPullback.of_horiz_isIso ⟨Category.id_comp _⟩
  have h₁ : IsPullback a (ψ ≫ e.inv) π U.val.ι :=
    (originalCobleDVRSecondGlobalReesChart_cartesian K v U).flip
  have h := h₀.paste_horiz h₁
  exact (congrArg₂ (fun b r => IsPullback b ψ π r) (Category.id_comp a)
    U.property.isoSpec_inv_ι).mp h

theorem originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian
    (U : (F K v).affineOpens) :
    IsPullback (nativeExceptionalFibreToCentre (J K v U))
      (originalCobleDVRSecondNativeExceptionalToGlobalW K v U)
      (originalCobleDVRSecondCenterAffineChart K v U)
      (originalCobleDVRSecondGlobalWToGamma K v) := by
  let I := J K v U
  let b := nativeExceptionalFibreToProj I
  let d := nativeExceptionalFibreToCentre I
  let q := nativeExceptionalCentreArrow I
  let a := originalCobleDVRSecondGlobalReesChart K v U
  let π := originalCobleDVRSecondGlobalProjection K v
  let j := originalCobleDVRSecondCenterAffineChart K v U
  let i := originalCobleDVRSecondCenterInclusion K v
  let p := originalCobleDVRSecondGlobalWToGamma K v
  let w := originalCobleDVRSecondGlobalWToSecond K v
  let n := originalCobleDVRSecondNativeExceptionalToGlobalW K v U
  have h₀ : IsPullback b d (reesProjToBaseSpec I) q :=
    IsPullback.of_hasPullback (reesProjToBaseSpec I) q
  have h₁ : IsPullback a (reesProjToBaseSpec I) π U.property.fromSpec :=
    affineRees_chart_cartesian_over_Spec K v U
  have hA : b ≫ a = n ≫ w := (originalCobleDVRSecondNativeExceptionalToGlobalW_cartesian K v U).w
  have hB : q ≫ U.property.fromSpec = j ≫ i :=
    (originalCobleDVRSecondCenterAffineChart_cartesian K v U).w
  have hOut : IsPullback (n ≫ w) d π (j ≫ i) :=
    (congrArg₂ (fun t l => IsPullback t d π l) hA hB).mp (h₀.paste_horiz h₁)
  have hRight : IsPullback w p π i := IsPullback.of_hasPullback π i
  have hTop : n ≫ p = d ≫ j := originalCobleDVRSecondNativeExceptionalToGlobalW_over_Gamma K v U
  exact (hOut.of_right hTop hRight).flip

end EPIPaperISexticProj.E0AlgebraicSpecialization
