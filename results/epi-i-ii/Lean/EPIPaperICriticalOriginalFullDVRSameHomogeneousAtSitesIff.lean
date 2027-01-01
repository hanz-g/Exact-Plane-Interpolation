import EPIPaperICriticalActualGenericProjectiveJetsToSecondSection
import EPIPaperICriticalOriginalRelativeMarkedHassePower

/-! Original homogeneous input over the full DVR: its exact marked
powers and the generic fibre's actual ordered atSites kernel agree.
This is before reducing mod t² and uses no geometric extension or
assumption of jet-surjectivity. -/
namespace EPIPaperI.CriticalOriginalFullDVRSameHomogeneousAtSitesIff
open MvPolynomial EPIOneMarkedRees EPI.PolynomialJet
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalOriginalRelativeMarkedHassePower
open EPIPaperI.CriticalActualGenericProjectiveJetsToSecondSection
open EPIPaperI.CriticalSameDVRHasseDescent
open EPIPaperI.CriticalMarkedPolynomialForwardLift

set_option autoImplicit false
noncomputable section
universe u
variable {k K : Type u} [Field k] [Field K]

private theorem same_integral_mark_power_maps_to_same_field (e : Base k →+* K)
    (p : Marks k) (i : Fin 10) (n : ℕ) (F : Plane k) (h : F ∈ mark p i ^ n) :
    MvPolynomial.map e F ∈ markedIdeal (e (p i).1, e (p i).2) ^ n := by
  apply (marked_iff (e (p i).1, e (p i).2) n (MvPolynomial.map e F)).mpr
  intro a b hab
  have hlow := (original_mark_power_iff_same_shifted_hasse p i n F).mp h (index a b)
    (show index a b 0 + index a b 1 < n by simpa only [index_fst, index_snd] using hab)
  rw [← map_shiftToMarkedOrigin_eq_field_shift e (p i) F, MvPolynomial.coeff_map, hlow, map_zero]

theorem original_full_DVR_marked_powers_iff_generic_atSites (e : Base k →+* K)
    (he : Function.Injective e) (p : Marks k) (n : Fin 10 → ℕ) {D : ℕ}
    (H : planeGrading (Base k) D) :
    (∀ i : Fin 10, TauCeti.dehomogenize (R := Base k) (0 : Fin 3) H.val ∈ (mark p i) ^ n i) ↔
      BiranII.atSites n (fun i => (e (p i).1, e (p i).2)) (D + 1)
        (originalGenericProjectiveJetCoefficients e H) = 0 := by
  let pK : Fin 10 → K × K := fun i => (e (p i).1, e (p i).2)
  let HK := originalGenericHomogeneousForm e H
  let c := originalGenericProjectiveJetCoefficients e H
  let F := TauCeti.dehomogenize (R := Base k) (0 : Fin 3) H.val
  have hc : formsOfJetCoefficients D c = HK := (formsOfJetCoefficients D).apply_symm_apply HK
  constructor
  · intro hm
    apply (original_fat_point_zero_iff_atSites n pK D c).mp
    rw [hc]
    funext i
    refine (originalFatPointValues_literal n pK D HK i).trans ?_
    change Ideal.Quotient.mk (markedIdeal (pK i) ^ n i)
      (TauCeti.dehomogenize (R := K) (0 : Fin 3) (MvPolynomial.map e H.val)) = 0
    rw [← TauCeti.map_dehomogenize]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (same_integral_mark_power_maps_to_same_field e p i (n i) F (hm i))
  · intro h i
    apply (original_mark_power_iff_same_shifted_hasse p i (n i) F).mpr
    exact integral_low_coefficients_of_field_marked_power e he (p i) (n i) F
      (generic_projective_jets_give_same_integral_polynomial_marked_powers e p n H h i)

end
end EPIPaperI.CriticalOriginalFullDVRSameHomogeneousAtSitesIff
