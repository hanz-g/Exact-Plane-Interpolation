import EPIPaperISexticOriginalCobleDVRSecondActualOldAmbientEveryNativeRow
import EPIActualAffineSpecReadGlobalCoefficient
import EPIPaperISexticOriginalCobleDVRSecondActualPrincipalFibre

/-! Transport the exact arbitrary native row product to the actual
ambient affine open in the original second Rees. Both actual frame
equations and the coefficient restriction use the same Spec read.
No new copy of the chart and no abstract principal coordinates. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite BiranII Scheme.IdealSheafData
open EPIPaperI.CobleSecondBlowupChart EPI.ActualAffineOpenSpecRingRead
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev B (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  CommRingCat.of (actualReesChart (I K v U) t)
private abbrev a := originalCobleDVRSecondGlobalDegreeOneArrow K v
private abbrev u (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) : B K v U t :=
  algebraMap Γ(F K v,U.val) (B K v U t) t.val
private abbrev z (U : (F K v).affineOpens) (t tτ : actualReesIndex (I K v U)) : B K v U t :=
  reesChartRatio (I K v U) t tτ
private abbrev p := originalCobleDVRSecondCoefficientProjection K v

local instance nativeArrow_open (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :
    IsOpenImmersion (a K v U t) :=
  @IsOpenImmersion.comp _ _ _
    (ambientNativeChartArrow (I K v U) t) (originalCobleDVRSecondGlobalReesChart K v U)
    (nativeAmbientChart_isOpenImmersion (I K v U) t)
    (originalCobleDVRSecondGlobalReesChart_isOpenImmersion K v U)

abbrev originalCobleDVRSecondActualEveryNativeRowAffine
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) : (Y K v).affineOpens :=
  ⟨(a K v U t).opensRange,isAffineOpen_opensRange (a K v U t)⟩
private abbrev V := originalCobleDVRSecondActualEveryNativeRowAffine K v
abbrev originalCobleDVRSecondActualEveryNativeRowRead
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :
    Γ(Y K v,(V K v U t).val) ≃+* B K v U t :=
  actualAffineOpenSpecRead (a K v U t) _ rfl (a K v U t).preimage_opensRange.ge
private abbrev E := originalCobleDVRSecondActualEveryNativeRowRead K v

abbrev originalCobleDVRSecondActualEveryNativeRowExceptionalGenerator
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :
    Γ(Y K v,(V K v U t).val) :=
  (E K v U t).symm (u K v U t)
abbrev originalCobleDVRSecondActualEveryNativeRowOldGenerator
    (U : (F K v).affineOpens) (t tτ : actualReesIndex (I K v U)) :
    Γ(Y K v,(V K v U t).val) :=
  (E K v U t).symm (z K v U t tτ)
private abbrev UGen := originalCobleDVRSecondActualEveryNativeRowExceptionalGenerator K v
private abbrev ZGen := originalCobleDVRSecondActualEveryNativeRowOldGenerator K v

theorem original_actual_every_native_row_tau_read
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :
    E K v U t ((Y K v).presheaf.map (V K v U t).val.leTop.op (originalCobleDVRSecondGlobalParameter K v)) =
      originalCobleDVRSecondGlobalDegreeOneCoeff K v U t (PowerSeries.X : PowerSeries K) :=
  actual_affine_Spec_read_global_pulled_coefficient (a K v U t) (p K v) (V K v U t).val
    rfl (a K v U t).preimage_opensRange.ge
    (CommRingCat.ofHom (originalCobleDVRSecondGlobalDegreeOneCoeff K v U t))
    (originalCobleDVRSecondGlobalDegreeOneArrow_over_coeff K v U t) PowerSeries.X

end EPIPaperISexticProj.E0AlgebraicSpecialization
