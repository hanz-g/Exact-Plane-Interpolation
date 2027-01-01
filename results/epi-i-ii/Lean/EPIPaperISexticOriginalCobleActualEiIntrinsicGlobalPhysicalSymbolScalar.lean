import EPIPaperISexticOriginalCobleActualEiPhysicalPairGlobalData
import EPIPaperISexticOriginalCobleActualEiPhysicalCubicCalibrationData
import EPIPaperISexticOriginalCobleDVRSecondEiCalibratedTargetScalarData
import EPIPaperISexticOriginalCobleActualEiCalibratedWeightedSymbolGlobalScalar

/-! On the original old E_i choose the scalar of the actual global weighted
    symbol after its ONE global extending calibration and its ONE original
    cubic normal comparison. The chosen scalar and its all-chart readback
    are independent of either prescribed A-contact, and do not require
    Stage16's W-polynomial localization coefficient. This is exactly the
    old-component common scalar used in the original pair calibration. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativeDoubleProductImage EPI.ActualNativeRegularProductPullback
open Stage18PairNative
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- Same actual global symbol, one scalar on the old component, with the
    full original native all-chart readback. No local branch, selected
    new frame, or coefficient ratio is introduced. -/
noncomputable def actual_original_Ei_intrinsic_global_physical_symbol_scalar
    (i : Fin 10) (d t : ℕ) (m : AS K t ⟶ BS K d)
    (G : OriginalCobleEiPhysicalPairGlobalData K i d t m)
    (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i)
    (k : Fin (t/2+1)) :=
  let e := G.extending
  let eA := (Scheme.Modules.pullback (f K i)).mapIso e.sourceIso
  let eB := originalCobleActualEiCalibratedExtendingTargetIso K i d
    e.targetOld e.sexticIso e.planeFactor e.plane_over
  let eN := originalCobleActualEiCalibratedWeightOneIso K (v K) i F.eNorm F.radiusIso
  let hk : 2*k.val≤t := by omega
  Classical.indefiniteDescription _
    (original_coble_actual_Ei_calibrated_weighted_symbol_global_scalar K (v K) i d (d/6) t k.val hk
      eA eB eN (G.symbol k))

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
