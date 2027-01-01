import EPIPaperICriticalOriginalRelativeIntegralHasseSemilinearSquare
import EPIPaperICriticalProjectiveGlobalSectionOverlap
import Lean.Elab.Tactic.Omega

/-! Direct plane Hasse entry for Paper I, Appendix A.3. It is evaluated on the original
homogeneous degree-D section, on the same marked point and same ordered Hasse row. This is not
the sextic transformed matrix in (13.2)–(13.3) and proves no ranks. -/
namespace EPIPaperI.CriticalOriginalPlaneFallbackHasseEntry
open AlgebraicGeometry CategoryTheory MvPolynomial EPIOneMarkedRees
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveGlobalSectionOverlap
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open EPIPaperI.CriticalActualGenericProjectiveJetsToSecondSection
open EPIPaperI.CriticalOriginalRelativeIntegralHasseSemilinearSquare
open EPIPaperI.CriticalOriginalRelativeIntegralHasseToGenericAtSites
open EPI.PolynomialJet
set_option autoImplicit false
noncomputable section
universe u
variable {k K : Type u} [Field k] [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

def originalPlaneFallbackColumn (D A B : ℕ) (h : A + B ≤ D) : planeGrading (Base k) D :=
  ⟨(X 0 ^ (D - (A + B)) * X 1 ^ A) * X 2 ^ B, by
    have hF := SetLike.mul_mem_graded
      (SetLike.mul_mem_graded (baseCoord_pow_degree (Base k) 0 (D - (A + B)))
        (baseCoord_pow_degree (Base k) 1 A)) (baseCoord_pow_degree (Base k) 2 B)
    have hD : ((D - (A + B)) * 1 + A * 1) + B * 1 = D := by omega
    exact Eq.mp (congrArg (fun j => ((X 0 ^ (D - (A + B)) * X 1 ^ A) * X 2 ^ B :
      MvPolynomial (Fin 3) (Base k)) ∈ planeGrading (Base k) j) hD) hF⟩

private theorem dehom_zero_on_original_succ (i : Fin 2) :
    TauCeti.dehomogenize (R := K) (0 : Fin 3) (X i.succ) = X i := by
  rw [TauCeti.dehomogenize_X, ← Fin.succAbove_zero_apply, Fin.insertNth_apply_succAbove]

theorem original_fallback_column_affine_value (e : Base k →+* K) (D A B : ℕ) (h : A+B ≤ D) :
    TauCeti.dehomogenize (R := K) (0 : Fin 3)
      (originalGenericHomogeneousForm e (originalPlaneFallbackColumn D A B h)).val =
      (X 0 : MvPolynomial (Fin 2) K) ^ A * X 1 ^ B := by
  change TauCeti.dehomogenize (R := K) (0 : Fin 3)
    (MvPolynomial.map e ((X 0 ^ (D - (A + B)) * X 1 ^ A) * X 2 ^ B)) = _
  have hz : TauCeti.dehomogenize (R := K) (0 : Fin 3) (X 0) = 1 := by
    rw [TauCeti.dehomogenize_X, Fin.insertNth_apply_same]
  have ho : TauCeti.dehomogenize (R := K) (0 : Fin 3) (X 1) = X 0 :=
    dehom_zero_on_original_succ (K := K) 0
  have ht : TauCeti.dehomogenize (R := K) (0 : Fin 3) (X 2) = X 1 :=
    dehom_zero_on_original_succ (K := K) 1
  simp only [map_mul, map_pow, MvPolynomial.map_X, hz, ho, ht, one_pow, one_mul]

theorem original_fallback_field_atSites_entry
    (e : Base k →+* K) (p : Marks k) (n : Fin 10 → ℕ)
    (D A B : ℕ) (h : A+B ≤ D) (i : Fin 10) (t : Fin (n i)) (a : Fin (t.val + 1)) :
    BiranII.atSites n (fun i => (e (p i).1, e (p i).2)) (D + 1)
      (originalGenericProjectiveJetCoefficients e (originalPlaneFallbackColumn D A B h)) i t a =
      (((A.choose a.val : K) * (e (p i).1) ^ (A - a.val)) *
        ((B.choose a.rev.val : K) * (e (p i).2) ^ (B - a.rev.val))) := by
  let pK : Fin 10 → K × K := fun i => (e (p i).1, e (p i).2)
  let H := originalPlaneFallbackColumn (k := k) D A B h
  let F := originalGenericHomogeneousForm e H
  let c := originalGenericProjectiveJetCoefficients e H
  have hc : formsOfJetCoefficients D c = F :=
    (formsOfJetCoefficients D).apply_symm_apply F
  have hh := original_fat_point_jet_square n pK D c
  rw [hc] at hh
  have hrow := congrArg (fun v : BiranII.Targets K n => v i t a) hh
  change quotientJet (pK i) (n i) (originalFatPointValues n pK D F i) t a =
    BiranII.atSites n pK (D + 1) c i t a at hrow
  rw [originalFatPointValues_literal, quotientJet_mk, original_fallback_column_affine_value e D A B h] at hrow
  have hcoeff := translated_coeff (pK i) (1 : K) A B a.val a.rev.val
  have hread : (shift (pK i) ((X 0 : MvPolynomial (Fin 2) K) ^ A * X 1 ^ B)).coeff
        (index a.val a.rev.val) =
        (((A.choose a.val : K) * (e (p i).1) ^ (A - a.val)) *
          ((B.choose a.rev.val : K) * (e (p i).2) ^ (B - a.rev.val))) := by
    simp only [map_one, one_mul, BiranII.digit] at hcoeff
    exact hcoeff.trans (congrArg₂ (· * ·) (mul_comm _ _) (mul_comm _ _))
  exact hrow.symm.trans hread

theorem original_fallback_integral_Hasse_entry_in_field
    (e : Base k →+* K) (p : Marks k) (n : Fin 10 → ℕ)
    (D A B : ℕ) (h : A+B ≤ D) (i : Fin 10) (t : Fin (n i)) (a : Fin (t.val + 1)) :
    e (actualIntegralOrderedHasseEvaluation p n D (originalPlaneFallbackColumn D A B h) i t a) =
      (((A.choose a.val : K) * (e (p i).1) ^ (A - a.val)) *
        ((B.choose a.rev.val : K) * (e (p i).2) ^ (B - a.rev.val))) :=
  (actual_original_integral_Hasse_entry_to_generic_atSites e p n
    (originalPlaneFallbackColumn D A B h) i t a).trans
      (original_fallback_field_atSites_entry e p n D A B h i t a)

end
end EPIPaperI.CriticalOriginalPlaneFallbackHasseEntry
