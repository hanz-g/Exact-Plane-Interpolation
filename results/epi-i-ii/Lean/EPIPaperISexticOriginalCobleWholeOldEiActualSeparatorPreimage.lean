import EPIPaperISexticOriginalCobleOldMarkFibrePolynomialCover
import EPIPaperISexticOriginalCobleOldExceptionalFibreActualLeft

/-! Transport the exact chosen old marked polynomial arrows onto the
whole actual old E_i, preserving their actual open ranges as the
preimages of the original separator opens. No separate P¹ model is
substituted, and the actual old inclusion is retained. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev π := originalCobleGluedOldProjection K
private abbrev μ (i : Fin 10) := originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := pullback.fst (π K) (μ K i)
private abbrev j := originalCobleOldLeftEmbedding K
private abbrev e (i : Fin 10) := originalCobleOldExceptionalLeftFibreIso K i

abbrev originalCobleWholeOldEiActualSeparatorPreimage
    (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (b : Fin 2) : (E K i).Opens :=
  (p K i) ⁻¹ᵁ (originalCobleOldSeparatorAffineOpen K (C.index b) C.sep).val

abbrev originalCobleWholeOldEiPolynomialArrow
    (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (b : Fin 2) :
    OldMarkedFibre₁_PolyChart K ⟶ E K i :=
  C.arrow b ≫ (e K i).hom

theorem original_coble_whole_old_Ei_polynomial_arrow_isOpenImmersion
    (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (b : Fin 2) :
    IsOpenImmersion (originalCobleWholeOldEiPolynomialArrow K i C b) := by
  let _ : IsOpenImmersion (C.arrow b) := C.open_immersion b
  change IsOpenImmersion (C.arrow b ≫ (e K i).hom)
  infer_instance

private theorem left_fibre_actual_separator_range
    (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (b : Fin 2) :
    let _ : IsOpenImmersion (C.arrow b) := C.open_immersion b
    (C.arrow b).opensRange =
      (OldMarkedFibre₁_toLeft K i ≫ j K) ⁻¹ᵁ (originalCobleOldSeparatorAffineOpen K (C.index b) C.sep).val := by
  let l := C.arrow b
  let q := OldMarkedFibre₁_toLeft K i
  let F := originalCobleOldActualSeparatorLeftArrow K (C.index b) C.sep
  let _ : IsOpenImmersion l := C.open_immersion b
  let _ : IsOpenImmersion F := originalCobleOldActualSeparatorLeftArrow_openImmersion K (C.index b) C.sep
  let _ : IsOpenImmersion (j K) := originalCobleOldLeftEmbedding_isOpenImmersion K
  have hR : (F ≫ j K).opensRange = (originalCobleOldSeparatorAffineOpen K (C.index b) C.sep).val :=
    originalCobleOldActualSeparatorLeftArrow_range_on_glued_old K (C.index b) C.sep
  have hJ : (q ≫ j K) ⁻¹ᵁ (F ≫ j K).opensRange = q ⁻¹ᵁ F.opensRange := by
    rw [Scheme.Hom.comp_preimage,Scheme.Hom.opensRange_comp,Scheme.Hom.preimage_image_eq]
  exact (actualCartesianOpensRange (C.cartesian b)).trans
    (hJ.symm.trans (congrArg (fun U : (Y K).Opens => (q ≫ j K) ⁻¹ᵁ U) hR))

theorem original_coble_whole_old_Ei_polynomial_arrow_range_is_actual_separator_preimage
    (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (b : Fin 2) :
    let l := originalCobleWholeOldEiPolynomialArrow K i C b
    let U := originalCobleWholeOldEiActualSeparatorPreimage K i C b
    let _ : IsOpenImmersion l := original_coble_whole_old_Ei_polynomial_arrow_isOpenImmersion K i C b
    l.opensRange = U := by
  let a := C.arrow b
  let q := OldMarkedFibre₁_toLeft K i ≫ j K
  let W := (originalCobleOldSeparatorAffineOpen K (C.index b) C.sep).val
  let l := originalCobleWholeOldEiPolynomialArrow K i C b
  let U := originalCobleWholeOldEiActualSeparatorPreimage K i C b
  let _ : IsOpenImmersion a := C.open_immersion b
  let _ : IsOpenImmersion l := original_coble_whole_old_Ei_polynomial_arrow_isOpenImmersion K i C b
  have hL : a.opensRange = q ⁻¹ᵁ W := left_fibre_actual_separator_range K i C b
  have hE : (e K i).hom ≫ p K i = q := (originalCobleOldExceptionalLeftFibreIso_over_both K i).1
  change l.opensRange = U
  apply Opens.ext
  change Set.range l = (U : Set (E K i))
  apply le_antisymm
  · rintro x ⟨z,rfl⟩
    have hz : a z ∈ q ⁻¹ᵁ W := hL.le (Scheme.Hom.mem_opensRange.mpr ⟨z,rfl⟩)
    have hPt : p K i ((e K i).hom (a z)) = q (a z) :=
      (Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun g : OldMarkedFibre₁ K i ⟶ Y K => g (a z)) hE)
    change p K i ((e K i).hom (a z)) ∈ W
    exact hPt.symm ▸ (show q (a z) ∈ W from hz)
  · intro x hx
    let y := (e K i).inv x
    have hEval : (e K i).hom y = x :=
      (Scheme.Hom.comp_apply (e K i).inv (e K i).hom x).symm.trans
        (congrArg (fun g : E K i ⟶ E K i => g x) (e K i).inv_hom_id)
    have hPt : q y = p K i x :=
      (congrArg (fun g : OldMarkedFibre₁ K i ⟶ Y K => g y) hE).symm.trans
        ((Scheme.Hom.comp_apply _ _ _).trans (congrArg (p K i) hEval))
    have hy : y ∈ q ⁻¹ᵁ W := by
      change q y ∈ W
      exact hPt.symm ▸ (show p K i x ∈ W from hx)
    obtain ⟨z,hz⟩ := Scheme.Hom.mem_opensRange.mp (hL.ge hy)
    exact ⟨z, (congrArg (e K i).hom hz).trans hEval⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
