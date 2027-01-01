import EPIPaperISexticOriginalCobleWholeOldEiOwnPulledPowerFrames
import EPIActualNativeTwoPolynomialGeneratorHomNegative

/-! The actual own labelled exceptional ideal power restricted as a
native module to the whole original E_i has no native maps to the
structure sheaf for every strictly positive power. Thus its genuine
dual has H⁰=0. No external O(r) model or assumed frame is present. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open EPI.ActualNativeTwoPolynomialGeneratorHomNegative
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev I (i : Fin 10) := originalCobleOldIndividualExceptionalIdeal K i
private abbrev M (i : Fin 10) (r : ℕ) : (E K i).Modules := (Scheme.Modules.pullback (p K i)).obj ((I K i)^r).sheaf
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_whole_old_Ei_own_pulled_power_Hom_zero
    (i : Fin 10) (r : ℕ) (hr : 0 < r) (m : M K i r ⟶ O (E K i)) : m = 0 := by
  obtain ⟨D⟩ := original_coble_whole_old_Ei_own_pulled_power_frames K i r
  let C := D.C
  let U := originalCobleWholeOldEiActualSeparatorPreimage K i C
  exact actual_native_two_polynomial_generator_powers_Hom_zero_to_unit (M K i r) U
    (original_coble_whole_old_Ei_actual_polynomial_preimages_cover K i C)
    D.basisSection D.basis
    (originalCobleWholeOldEiNativePolynomialRead K i C)
    (originalCobleWholeOldEiNativeLaurentRead K i C)
    (original_coble_whole_old_Ei_native_left_restriction K i C)
    (original_coble_whole_old_Ei_native_right_restriction K i C)
    D.ratio r hr D.ratioRead D.transition m

end EPIPaperISexticProj.E0AlgebraicSpecialization
