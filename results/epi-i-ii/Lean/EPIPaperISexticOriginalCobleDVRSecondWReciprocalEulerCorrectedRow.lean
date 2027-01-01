import EPIPaperISexticOriginalCobleDVRSecondWLocalReciprocalEulerCoefficient
import EPIPaperICobleSecondNativeEulerShearedRowRatios

/-! The reciprocal Euler p_z projection is the quotient of the genuine
corrected native generator δ̃g∞−τ by the unchanged g∞ on this actual
original W chart. No assertion of a global p_z is used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev W₀ (U : (Y K v).affineOpens) :=
  (originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K v U).isoPullback.hom
private abbrev N (U : (Y K v).affineOpens) (s : actualReesIndex (I K v U)) :=
  nativeExceptionalChartRing (I K v U) s
private abbrev A (U : (Y K v).affineOpens) (s : actualReesIndex (I K v U)) :=
  nativeExceptionalFibreChart (I K v U) s ≫ W₀ K v U
private abbrev G (R : Type u) [CommRing R] := MvPolynomial.homogeneousSubmodule (Fin 2) R
private abbrev V (R : Type u) [CommRing R] (i : Fin 2) := Proj.basicOpen (G R) (MvPolynomial.X i)

set_option maxRecDepth 1600 in
theorem original_Coble_W_local_reciprocal_Euler_reads_actual_sheared_row
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s) (δ : Γ(Y K v,U.val))
    (hRow : δ*s.val-t.val ≠ 0)
    (h : ⊤ ≤ (A K v U s ≫ originalCobleDVRSecondW_localReciprocalEulerProjection K v U t s R
      (Ideal.Quotient.mk (I K v U) δ)) ⁻¹ᵁ V K 1) :
    (Scheme.ΓSpecIso (CommRingCat.of (N K v U s))).hom
      ((A K v U s ≫ originalCobleDVRSecondW_localReciprocalEulerProjection K v U t s R
        (Ideal.Quotient.mk (I K v U) δ)).appLE (V K 1) ⊤ h
        (Proj.awayToSection (G K) (MvPolynomial.X (1 : Fin 2))
          (TauCeti.MvPolynomial.awayXRatio (R := K) 1 0))) =
    nativeExceptionalChartQuotient (I K v U) s
      (reesChartRatio (I K v U) s (reciprocalEulerNativeRow (I K v U) s t δ hRow)) :=
  (original_Coble_W_local_reciprocal_Euler_coefficient_on_true_second_affine_chart
    K v U t s R (Ideal.Quotient.mk (I K v U) δ) h).trans
      (actual_native_reciprocal_Euler_row_ratio (I K v U) s t δ hRow).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
