import EPIPaperICriticalProjectiveFormsFatPointJets
import EPIPaperICriticalActualRelativeReesSecondProjectiveFrame
import EPIPaperICriticalSameDVRHasseDescent
import EPIPaperICriticalActualRelativeReesSecondWeightedGlobal

/-! An original integral homogeneous polynomial with zero generic jets
at the same ten marks gives a weighted section in the actual mod-t²
Rees space. The ideal-module inclusion returns exactly the coefficient
of the homogeneous section in the actual X₀^D frame. -/
namespace EPIPaperI.CriticalActualGenericProjectiveJetsToSecondSection
open AlgebraicGeometry CategoryTheory MvPolynomial BiranII EPIOneMarkedRees
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesSecondOpenChart
open EPIPaperI.CriticalActualRelativeReesSecondProjectiveFrame
open EPIPaperI.CriticalActualRelativeReesSecondWeightedSheaf
open EPIPaperI.CriticalActualRelativeReesSecondWeightedGlobal
open EPIPaperI.CriticalSameDVRHasseDescent
open scoped AlgebraicGeometry

noncomputable section
set_option autoImplicit false
universe u
variable {k K : Type u} [Field k] [Field K]

def originalGenericHomogeneousForm (e : Base k →+* K) {D : ℕ}
    (H : planeGrading (Base k) D) : PlaneForms K D :=
  ⟨MvPolynomial.map e H.val,
    (mem_homogeneousSubmodule _ _).mpr (((mem_homogeneousSubmodule _ _).mp H.property).map e)⟩

def originalGenericProjectiveJetCoefficients (e : Base k →+* K) {D : ℕ}
    (H : planeGrading (Base k) D) : Lower K (D + 1) :=
  (formsOfJetCoefficients D).symm (originalGenericHomogeneousForm e H)

theorem generic_projective_jets_give_same_integral_polynomial_marked_powers
    (e : Base k →+* K) (p : Marks k) (n : Fin 10 → ℕ) {D : ℕ}
    (H : planeGrading (Base k) D)
    (hjet : BiranII.atSites n (fun i ↦ (e (p i).1, e (p i).2)) (D + 1)
      (originalGenericProjectiveJetCoefficients e H) = 0) :
    ∀ i : Fin 10, MvPolynomial.map e (TauCeti.dehomogenize (R := Base k) (0 : Fin 3) H.val) ∈
      markedIdeal (e (p i).1, e (p i).2) ^ n i := by
  let pK : Fin 10 → K × K := fun i ↦ (e (p i).1, e (p i).2)
  let HK := originalGenericHomogeneousForm e H
  let c := originalGenericProjectiveJetCoefficients e H
  have hc : formsOfJetCoefficients D c = HK := (formsOfJetCoefficients D).apply_symm_apply HK
  have hq := (original_fat_point_zero_iff_atSites n pK D c).mpr hjet
  have hz : originalFatPointValues n pK D HK = 0 :=
    Eq.mp (congrArg (fun F : PlaneForms K D ↦ originalFatPointValues n pK D F = 0) hc) hq
  intro i
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [TauCeti.map_dehomogenize]
  exact (originalFatPointValues_literal n pK D HK i).symm.trans (congrFun hz i)

theorem original_generic_jets_imply_second_projective_weighted_frame_coefficient
    (e : Base k →+* K) (he : Function.Injective e)
    (p : Marks k) (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) {D : ℕ}
    (H : planeGrading (Base k) D)
    (hjet : BiranII.atSites n (fun i ↦ (e (p i).1, e (p i).2)) (D + 1)
      (originalGenericProjectiveJetCoefficients e H) = 0) :
    originalSecondProjectiveFrameScalar p H ∈ (originalSecondWeightedSheaf p n).sections ⊤ := by
  rw [original_second_projective_scalar_same_F]
  apply original_second_global_weighted_membership_of_all_low_coefficients p hp n
  exact original_low_coefficients_mod_t_square_of_same_field_marked_power e he p n _
    (generic_projective_jets_give_same_integral_polynomial_marked_powers e p n H hjet)

def originalSecondWeightedProjectiveFrameSection
    (e : Base k →+* K) (he : Function.Injective e)
    (p : Marks k) (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) {D : ℕ}
    (H : planeGrading (Base k) D)
    (hjet : BiranII.atSites n (fun i ↦ (e (p i).1, e (p i).2)) (D + 1)
      (originalGenericProjectiveJetCoefficients e H) = 0) :
    Γ((originalSecondWeightedSheaf p n).sheaf, ⊤) :=
  (originalSecondWeightedSheaf p n).sectionMk (originalSecondProjectiveFrameScalar p H)
    (original_generic_jets_imply_second_projective_weighted_frame_coefficient e he p hp n H hjet)

theorem original_second_weighted_projective_frame_section_readback
    (e : Base k →+* K) (he : Function.Injective e)
    (p : Marks k) (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) {D : ℕ}
    (H : planeGrading (Base k) D)
    (hjet : BiranII.atSites n (fun i ↦ (e (p i).1, e (p i).2)) (D + 1)
      (originalGenericProjectiveJetCoefficients e H) = 0) :
    Scheme.Modules.Hom.app (originalSecondWeightedSheaf p n).sheafι ⊤
      (originalSecondWeightedProjectiveFrameSection e he p hp n H hjet) =
      originalSecondProjectiveFrameScalar p H := rfl

end
end EPIPaperI.CriticalActualGenericProjectiveJetsToSecondSection
