import EPIPaperISexticOriginalCobleDVRSecondWLocalNormalizedNativeRows
import EPIPaperISexticOriginalCobleDVRSecondPhysicalAxisChosen

/-! Exact native row supports for the original chosen physical off-A
axis T, using the literal normalizing unit and correction polynomial
on its own native quotient. No abstract Euler-coordinate assumption. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev T (b : Bool) := OriginalCobleDVRSecondPhysicalAxisChosenData K v b
private abbrev c (b : Bool) (S : T K v b) :=
  (originalCobleDVRSecondPhysicalAxisChosenRead K v b S)
    (originalCobleDVRSecondAxisEulerNumerator K b) * (↑(S.d⁻¹) : D K v S.r.U)
private abbrev δ (b : Bool) (S : T K v b) :=
  ((originalCobleDVRSecondPhysicalAxisChosenRead K v b S) Polynomial.X)^2

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_offA_finite_axis_normalized_native_rows
    (S : T K v false) [Nontrivial (D K v S.r.U)] :
    let P := originalCobleDVRSecondPhysicalAxisChosenProjection K v false S
    Nonempty (OriginalCobleWLocalNativeEulerRow K v S.r.U S.r.tτ S.r.tg P 0 (S.a : D K v S.r.U) (-c K v false S)) ∧
    Nonempty (OriginalCobleWLocalNativeEulerRow K v S.r.U S.r.tτ S.r.tg P 1
      ((δ K v false S)*(S.a : D K v S.r.U)) (1-(δ K v false S)*(c K v false S))) :=
  original_Coble_W_local_finite_normalized_native_rows K v S.r.U S.r.tτ S.r.tg S.R
    S.r.pair S.r.g_regular S.r.tau_regular S.a (c K v false S) (δ K v false S)

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_offA_reciprocal_axis_normalized_native_rows
    (S : T K v true) [Nontrivial (D K v S.r.U)] :
    let P := originalCobleDVRSecondPhysicalAxisChosenProjection K v true S
    Nonempty (OriginalCobleWLocalNativeEulerRow K v S.r.U S.r.tτ S.r.tg P 0
      ((δ K v true S)*(S.a : D K v S.r.U)) (-1-(δ K v true S)*(c K v true S))) ∧
    Nonempty (OriginalCobleWLocalNativeEulerRow K v S.r.U S.r.tτ S.r.tg P 1 (S.a : D K v S.r.U) (-c K v true S)) :=
  original_Coble_W_local_reciprocal_normalized_native_rows K v S.r.U S.r.tτ S.r.tg S.R
    S.r.pair S.r.g_regular S.r.tau_regular S.a (c K v true S) (δ K v true S)

end EPIPaperISexticProj.E0AlgebraicSpecialization
