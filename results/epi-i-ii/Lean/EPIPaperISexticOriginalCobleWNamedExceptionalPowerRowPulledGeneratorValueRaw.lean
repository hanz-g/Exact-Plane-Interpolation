import EPIPaperISexticOriginalCobleWNamedExceptionalPowerGeneratorValue
import EPIPaperISexticOriginalCobleWNamedNormalCalibratedRowActualGeneratorValue

/-! Only the actual same-row specialization of the all-generator ePow value. No canonical target
or composite evaluation. The exact generator and regularity/principal proofs are those in the
original row statement, not new choices. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory Opposite BiranII Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev F := originalCobleDVRFirstGlued K (v K)
private abbrev I (U : (F K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal U
private abbrev V := originalCobleDVRSecondActualEveryNativeRowAffine K (v K)
private abbrev g := originalCobleDVRSecondActualEveryNativeRowExceptionalGenerator K (v K)
private abbrev eqs (U : (F K).affineOpens) (t tτ : actualReesIndex (I K U))
    (hτ : tτ.val=originalCobleDVRSecondAffineTau K (v K) U) :=
  original_actual_every_native_row_affine_equations K (v K) U t tτ hτ

set_option maxRecDepth 1600 in
theorem original_Coble_W_named_exceptional_power_row_pulled_generator_value_raw
    (n : ℕ) (U : (F K).affineOpens) (t tτ : actualReesIndex (I K U))
    (hτ : tτ.val=originalCobleDVRSecondAffineTau K (v K) U) : type_of% (
  original_actual_W_named_normal_pulled_tensor_power_generator_value K n (V K U t) (g K U t)
    (eqs K U t tτ hτ).2.2.2.1 (eqs K U t tτ hτ).2.1
) :=
  original_actual_W_named_normal_pulled_tensor_power_generator_value K n (V K U t) (g K U t)
    (eqs K U t tτ hτ).2.2.2.1 (eqs K U t tτ hτ).2.1

end EPIPaperISexticProj.E0AlgebraicSpecialization
