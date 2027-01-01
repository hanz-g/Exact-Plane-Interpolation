import EPIPaperISexticOriginalCobleOldEiActualWeightedCoefficientModules
import EPIPaperISexticOriginalCobleWholeOldEiOwnPulledPowerHomNegative

/-! Actual lower-weight coefficient line on the original labelled
E_i. All foreign and cubic factors use their genuine native
trivializations, leaving the dual of the own ideal power t-ℓ.
This proves vanishing of a native coefficient that has descended to
this line, for ℓ<t. Jet descent remains a separate geometric input. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev j (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_coble_actual_weighted_coefficient_Hom_zero_below_weight_t
    (i : Fin 10) (t ell k : ℕ) (n : ℤ) (h : ell < t)
    (eZ : O (Z K i) ≅ (Scheme.Modules.pullback (j K i)).obj (D K i).sheaf)
    (m : originalCobleOldEiActualWeightedSource K i (t-ell) t k ⟶
      originalCobleOldEiActualWeightedTarget K i n) : m = 0 := by
  let eA := originalCobleOldEiActualWeightedSourceRemoveTrivialFactors K i (t-ell) t k eZ
  obtain ⟨_,_,eB,_⟩ := original_coble_whole_old_Ei_plane_twist_same_original_A_frame K i n
  have hm : eA.inv ≫ m ≫ eB.inv = 0 :=
    original_coble_whole_old_Ei_own_pulled_power_Hom_zero K i (t-ell)
      (Nat.sub_pos_of_lt h) (eA.inv ≫ m ≫ eB.inv)
  apply (cancel_epi eA.inv).mp
  apply (cancel_mono eB.inv).mp
  simpa only [comp_zero,zero_comp,Category.assoc] using hm

end EPIPaperISexticProj.E0AlgebraicSpecialization
