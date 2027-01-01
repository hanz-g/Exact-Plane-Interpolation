import EPIPaperIIdealSheafSectionsOpenCover
import EPIPaperICriticalActualRelativeReesSecondPolynomialIdealOpen
import EPIPaperICriticalActualRelativeReesSecondWeightedOffCenterOpen

/-! Actual global structure-ideal membership on the original second-order
Rees model. The twenty marked tests are the literal chart tests for the
same F, and the off-centre arm contributes the unit ideal. -/
namespace EPIPaperI.CriticalActualRelativeReesSecondWeightedGlobal
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalMarkedPolynomialForwardLift
open EPIPaperI.CriticalActualMarkedCutSecondOrder
open EPIPaperI.CriticalActualRelativeReesSecondOpenChart
open EPIPaperI.CriticalActualRelativeReesSecondMarkedCover
open EPIPaperI.CriticalActualRelativeReesSecondAmbientPolynomial
open EPIPaperI.CriticalActualRelativeReesSecondWeightedSheaf
open EPIPaperI.CriticalActualRelativeReesSecondPolynomialIdealOpen
open EPIPaperI.CriticalActualRelativeReesSecondWeightedOffCenterOpen
open scoped AlgebraicGeometry
set_option autoImplicit false

universe u
variable {k : Type u} [Field k]

theorem original_second_marked_cover_is_polynomial_test_open
    (p : Marks k) (i : Fin 10) (a : Fin 2) :
    originalSecondCover p (.inl (i, a)) = secondCutImage p i a := by
  let j := originalCutSecondOpenMap p i a
  let _ : IsOpenImmersion j := original_cut_secondOpenMap_isOpenImmersion p i a
  change j.opensRange = j ''ᵁ (⊤ : (Spec (CommRingCat.of (CutSecond p i a))).Opens)
  exact (Scheme.Hom.image_top_eq_opensRange j).symm

theorem original_second_global_weighted_membership_iff_actual_cuts
    (p : Marks k) (hp : Function.Injective (centralMarks p))
    (n : Fin 10 → ℕ) (F : Plane k) :
    (originalSecondPolynomialSection p).hom F ∈ (originalSecondWeightedSheaf p n).sections ⊤ ↔
      ∀ (i : Fin 10) (a : Fin 2),
        Ideal.Quotient.mk (cutSecondIdeal p i a) (cutCoeff p i a F) ∈
          Ideal.span {((Ideal.Quotient.mk (cutSecondIdeal p i a))
            (cutCoeff p i a (axis p i a))) ^ n i} := by
  let Y := OriginalReesSecond p
  let J := originalSecondWeightedSheaf p n
  let s : Γ(Y, ⊤) := (originalSecondPolynomialSection p).hom F
  let test : Y.Opens → Prop := fun V =>
    Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s ∈ J.sections V
  have hcover : s ∈ J.sections ⊤ ↔ ∀ b, test (originalSecondCover p b) :=
    EPIPaperI.IdealSheafSectionsOpenCover.mem_sections_top_iff_open_cover
      J (originalSecondCover p) (original_second_marked_and_off_center_cover p hp) s
  have hmarked (i : Fin 10) (a : Fin 2) :
      test (originalSecondCover p (.inl (i, a))) ↔
        Ideal.Quotient.mk (cutSecondIdeal p i a) (cutCoeff p i a F) ∈
          Ideal.span {((Ideal.Quotient.mk (cutSecondIdeal p i a))
            (cutCoeff p i a (axis p i a))) ^ n i} :=
    (congrArg test (original_second_marked_cover_is_polynomial_test_open p i a)).to_iff.trans
      (original_second_polynomial_mem_actual_weighted_open_iff p i a n F)
  refine hcover.trans ⟨fun h i a => (hmarked i a).mp (h (.inl (i, a))), ?_⟩
  intro h v
  rcases v with ⟨i, a⟩ | ⟨⟩
  · exact (hmarked i a).mpr (h i a)
  · change Y.presheaf.map (homOfLE (le_top : originalSecondOffCenterOpen p ≤ ⊤)).op s ∈
      (originalSecondWeightedSheaf p n).sections (originalSecondOffCenterOpen p)
    rw [original_second_weighted_sections_top_off_center]
    exact Submodule.mem_top

theorem original_second_global_weighted_membership_of_all_low_coefficients
    (p : Marks k) (hp : Function.Injective (centralMarks p))
    (n : Fin 10 → ℕ) (F : Plane k)
    (hzero : ∀ (i : Fin 10) (d : Fin 2 →₀ ℕ), d 0 + d 1 < n i →
      ((MvPolynomial.map (Ideal.Quotient.mk (baseSecondIdeal k)))
        (shiftToMarkedOrigin (EPIOneMarkedRees.markCoordinate (p i)) F)).coeff d = 0) :
    (originalSecondPolynomialSection p).hom F ∈ (originalSecondWeightedSheaf p n).sections ⊤ := by
  apply (original_second_global_weighted_membership_iff_actual_cuts p hp n F).mpr
  intro i a
  simpa only [Ideal.span_singleton_pow] using
    (actual_cut_second_order_forward_principal_power p i a (n i) F (hzero i))

end EPIPaperI.CriticalActualRelativeReesSecondWeightedGlobal
