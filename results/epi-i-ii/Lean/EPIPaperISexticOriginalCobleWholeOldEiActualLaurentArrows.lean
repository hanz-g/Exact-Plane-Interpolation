import EPIPaperISexticOriginalCobleWholeOldEiActualSeparatorPreimage
import EPIPaperISexticOriginalCobleOldMarkFibreNativeLaurent

/-! Transport both actual Laurent arrows, and the actual two-open cover,
to the whole original marked exceptional fibre. These are the old
separator preimages in the true original closed E_i. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open EPI.ActualBinaryPolynomialOpenLaurent
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev H (i : Fin 10) := originalCobleOldExceptionalLeftFibreIso K i
private abbrev a (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (b : Fin 2) :=
  originalCobleWholeOldEiPolynomialArrow K i C b
private abbrev U (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (b : Fin 2) :=
  originalCobleWholeOldEiActualSeparatorPreimage K i C b

abbrev originalCobleWholeOldEiActualLaurentArrow
    (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) : Spec (T K) ⟶ E K i :=
  L K ≫ a K i C 0

theorem original_coble_whole_old_Ei_actual_Laurent_arrow_eq_reciprocal
    (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) :
    originalCobleWholeOldEiActualLaurentArrow K i C = R K ≫ a K i C 1 := by
  obtain ⟨e,hL,hR⟩ := original_old_marked_fibre_both_native_Laurent_arrows K C
  have h : L K ≫ C.arrow 0 = R K ≫ C.arrow 1 := by
    rw [← hL, ← hR,Category.assoc,Category.assoc,pullback.condition]
  change L K ≫ (C.arrow 0 ≫ (H K i).hom) = R K ≫ (C.arrow 1 ≫ (H K i).hom)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ (H K i).hom) h).trans (Category.assoc _ _ _))

theorem original_coble_whole_old_Ei_actual_Laurent_arrow_openImmersion
    (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) :
    IsOpenImmersion (originalCobleWholeOldEiActualLaurentArrow K i C) := by
  let _ : IsOpenImmersion (L K) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := P K) (Polynomial.X : Polynomial K)
  let _ : IsOpenImmersion (a K i C 0) :=
    original_coble_whole_old_Ei_polynomial_arrow_isOpenImmersion K i C 0
  change IsOpenImmersion (L K ≫ a K i C 0)
  infer_instance

theorem original_coble_whole_old_Ei_actual_Laurent_range
    (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) :
    let d := originalCobleWholeOldEiActualLaurentArrow K i C
    let _ : IsOpenImmersion d := original_coble_whole_old_Ei_actual_Laurent_arrow_openImmersion K i C
    d.opensRange = U K i C 0 ⊓ U K i C 1 := by
  let _ : IsOpenImmersion (a K i C 0) :=
    original_coble_whole_old_Ei_polynomial_arrow_isOpenImmersion K i C 0
  let _ : IsOpenImmersion (a K i C 1) :=
    original_coble_whole_old_Ei_polynomial_arrow_isOpenImmersion K i C 1
  let _ : IsOpenImmersion (C.arrow 0) := C.open_immersion 0
  let _ : IsOpenImmersion (C.arrow 1) := C.open_immersion 1
  let _ : IsOpenImmersion (L K) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := P K) (Polynomial.X : Polynomial K)
  let d := originalCobleWholeOldEiActualLaurentArrow K i C
  let _ : IsOpenImmersion d := original_coble_whole_old_Ei_actual_Laurent_arrow_openImmersion K i C
  have h₀ : (a K i C 0).opensRange = U K i C 0 :=
    original_coble_whole_old_Ei_polynomial_arrow_range_is_actual_separator_preimage K i C 0
  have h₁ : (a K i C 1).opensRange = U K i C 1 :=
    original_coble_whole_old_Ei_polynomial_arrow_range_is_actual_separator_preimage K i C 1
  have hPre : (a K i C 0) ⁻¹ᵁ (a K i C 1).opensRange =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) := by
    change (C.arrow 0 ≫ (H K i).hom) ⁻¹ᵁ (C.arrow 1 ≫ (H K i).hom).opensRange = _
    rw [Scheme.Hom.comp_preimage, Scheme.Hom.opensRange_comp, Scheme.Hom.preimage_image_eq]
    exact original_old_marked_fibre_poly_overlap_basicOpen K C
  have hL : (L K).opensRange = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) :=
    Scheme.Hom.opensRange_localizationAway (R := P K) (Polynomial.X : Polynomial K)
  change (L K ≫ a K i C 0).opensRange = _
  rw [Scheme.Hom.opensRange_comp, hL, ← hPre, Scheme.Hom.image_preimage_eq_opensRange_inf,h₀,h₁]

theorem original_coble_whole_old_Ei_actual_polynomial_preimages_cover
    (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) :
    (⊤ : (E K i).Opens) ≤ ⨆ b : Fin 2, U K i C b := by
  intro x _
  let y := (H K i).inv x
  have hy : y ∈ Set.range (C.arrow 0) ∪ Set.range (C.arrow 1) :=
    C.cover.symm ▸ Set.mem_univ y
  have he : (H K i).hom y = x :=
    (Scheme.Hom.comp_apply (H K i).inv (H K i).hom x).symm.trans
      (congrArg (fun f : E K i ⟶ E K i => f x) (H K i).inv_hom_id)
  have hm (b : Fin 2) (hb : y ∈ Set.range (C.arrow b)) : x ∈ U K i C b := by
    let _ : IsOpenImmersion (a K i C b) :=
      original_coble_whole_old_Ei_polynomial_arrow_isOpenImmersion K i C b
    have hRange : (a K i C b).opensRange = U K i C b :=
      original_coble_whole_old_Ei_polynomial_arrow_range_is_actual_separator_preimage K i C b
    obtain ⟨z,hz⟩ := hb
    exact hRange.le (Scheme.Hom.mem_opensRange.mpr ⟨z,(congrArg (H K i).hom hz).trans he⟩)
  apply Opens.mem_iSup.mpr
  rcases hy with h | h
  · exact ⟨0,hm 0 h⟩
  · exact ⟨1,hm 1 h⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
