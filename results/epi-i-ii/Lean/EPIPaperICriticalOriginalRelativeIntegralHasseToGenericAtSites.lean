import EPIPaperICriticalOriginalRelativeMarkedHasseRowOrder
import EPIPaperICriticalOriginalBoundedOrderedFatPointEvaluation
import EPIPaperICriticalActualGenericProjectiveJetsToSecondSection

/-! Literal base change of each column entry, not just the kernel.
The existing original field-valued jet square and integral affine shift
carry all Fin 10 labels, homogeneous forms and coefficient indices. -/
namespace EPIPaperI.CriticalOriginalRelativeIntegralHasseToGenericAtSites
open MvPolynomial EPIOneMarkedRees
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open EPIPaperI.CriticalActualGenericProjectiveJetsToSecondSection
open EPIPaperI.CriticalSameDVRHasseDescent
open EPIPaperI.CriticalMarkedPolynomialForwardLift
open EPIPaperI.CriticalOriginalBoundedOrderedFatPointEvaluation
open EPIPaperI.CriticalOriginalRelativeMarkedHasseRowOrder
open EPI.PolynomialJet

set_option autoImplicit false
noncomputable section
universe u
variable {k K : Type u} [Field k] [Field K]
theorem actual_original_integral_Hasse_entry_to_generic_atSites
    (e : Base k →+* K) (p : Marks k) (n : Fin 10 → ℕ) {D : ℕ}
    (H : planeGrading (Base k) D)
    (i : Fin 10) (j : Fin (n i)) (a : Fin (j.val + 1)) :
    e (actualOrderedFatPointOriginalHasseTargets p n
      (actualBoundedOrderedFatPointEvaluation p n D H) i j a) =
      BiranII.atSites n (fun i => (e (p i).1, e (p i).2)) (D + 1)
        (originalGenericProjectiveJetCoefficients e H) i j a := by
  let pK : Fin 10 → K × K := fun i => (e (p i).1, e (p i).2)
  let HG := originalGenericHomogeneousForm e H
  let c := originalGenericProjectiveJetCoefficients e H
  let F : Plane k := TauCeti.dehomogenize (R := Base k) (0 : Fin 3) H.val
  let b := EPI.PolynomialJet.index a.val a.rev.val
  have hcol : actualBoundedOrderedFatPointEvaluation p n D H =
      fun i : Fin 10 => Ideal.Quotient.mk ((mark p i) ^ n i) F :=
    funext (actualBoundedOrderedFatPointEvaluation_apply p n H)
  have hrow : actualOrderedFatPointOriginalHasseTargets p n
      (actualBoundedOrderedFatPointEvaluation p n D H) i j a =
      (shiftToMarkedOrigin (markCoordinate (p i)) F).coeff b :=
    (congrArg (fun q => actualOrderedFatPointOriginalHasseTargets p n q i j a) hcol).trans
      (actualMarkedPowerOriginalHasseRows_apply p i (n i) F j a)
  have hfield : formsOfJetCoefficients D c = HG :=
    (formsOfJetCoefficients D).apply_symm_apply HG
  have hjet := original_fat_point_jet_square n pK D c
  rw [hfield] at hjet
  have hv := congrArg (fun q : BiranII.Targets K n => q i j a) hjet
  change quotientJet (pK i) (n i) (originalFatPointValues n pK D HG i) j a =
      BiranII.atSites n pK (D + 1) c i j a at hv
  rw [originalFatPointValues_literal, quotientJet_mk] at hv
  have hm : MvPolynomial.map e F = TauCeti.dehomogenize (R := K) (0 : Fin 3) HG.val :=
    TauCeti.map_dehomogenize e (0 : Fin 3) H.val
  have hn : e ((shiftToMarkedOrigin (markCoordinate (p i)) F).coeff b) =
      (shift (pK i) (TauCeti.dehomogenize (R := K) (0 : Fin 3) HG.val)).coeff b := by
    rw [← MvPolynomial.coeff_map, map_shiftToMarkedOrigin_eq_field_shift, hm]
  exact (congrArg e hrow).trans (hn.trans hv)

end
end EPIPaperI.CriticalOriginalRelativeIntegralHasseToGenericAtSites
