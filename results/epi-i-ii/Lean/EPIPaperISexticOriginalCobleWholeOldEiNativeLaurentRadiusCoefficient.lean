import EPIPaperISexticOriginalCobleWholeOldEiNativeCoefficientCharts
import EPIPaperISexticOriginalCobleWholeOldEiNativeLaurentOverSeparator
import EPIPaperISexticOriginalCobleOldActualSeparatorAmbientRadiusTransition
import EPIActualAffineReadPulledOpenTop

/-! The true ambient radius ratio, after pullback to the exact original
marked exceptional fibre, is the Laurent image of Polynomial.X. This
is not an imposed transition scalar or a replacement P¹. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace BiranII EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero EPI.CobleReesSeparatorCut
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open EPI.ActualBinaryPolynomialOpenLaurent EPI.ActualAffineOpenSpecRingRead
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev J := OriginalCobleOldCoordinateCenter K
private abbrev p (i : Fin 10) := pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev j := originalCobleOldLeftEmbedding K
private abbrev B (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) :=
  CommRingCat.of (Cut (J K) (C.index 0) C.sep)
private abbrev q (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) : B K i C ⟶ P K :=
  CommRingCat.ofHom (C.q 0)
private abbrev a (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) :=
  originalCobleOldActualSeparatorLeftArrow K (C.index 0) C.sep ≫ j K
private abbrev V (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (b : Fin 2) :=
  (originalCobleOldSeparatorAffineOpen K (C.index b) C.sep).val
private abbrev H (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) := V K i C 0 ⊓ V K i C 1
private abbrev d (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) :=
  originalCobleWholeOldEiActualLaurentArrow K i C
private abbrev w (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) :=
  includeChart (J K) (C.index 0) C.sep (reesChartRatio (J K) (C.index 0) (C.index 1))

private theorem actual_Laurent_Spec_coefficient_composite
    (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i) (c : B K i C) :
    (Scheme.ΓSpecIso (T K)).hom
      ((L K ≫ Spec.map (q K i C)).appTop ((Scheme.ΓSpecIso (B K i C)).inv c)) =
      algebraMap (Polynomial K) (standardBinaryLaurentRing K) ((q K i C).hom c) := by
  let A := CommRingCat.ofHom (algebraMap (Polynomial K) (standardBinaryLaurentRing K))
  let g := Spec.map (q K i C)
  let v := (Scheme.ΓSpecIso (B K i C)).inv c
  have h := ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop (L K) g) v
  exact (congrArg (Scheme.ΓSpecIso (T K)).hom h).trans
    ((ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality A) (g.appTop v)).trans
      (congrArg A.hom ((ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (q K i C)) v).trans
        (congrArg (q K i C).hom ((Scheme.ΓSpecIso (B K i C)).inv_hom_id_apply c)))))

theorem original_coble_whole_old_Ei_native_Laurent_radius_coefficient
    (i : Fin 10) (C : ActualOldMarkedFibrePolynomialCover K i)
    (u : (H K i C).toScheme ⟶ Spec (B K i C))
    (hu : u ≫ a K i C = (H K i C).ι)
    (r : Γ(Y K,H K i C))
    (hr : (H K i C).topIso.inv r = (originalCobleOldSeparatorRead K (C.index 0) C.sep u).hom (w K i C)) :
    originalCobleWholeOldEiNativeLaurentRead K i C ((p K i).app (H K i C) r) =
      algebraMap (Polynomial K) (standardBinaryLaurentRing K) Polynomial.X := by
  let h := H K i C
  let f := p K i
  let l := d K i C
  let _ : IsOpenImmersion l := original_coble_whole_old_Ei_actual_Laurent_arrow_openImmersion K i C
  have hRange : l.opensRange = f ⁻¹ᵁ h := original_coble_whole_old_Ei_actual_Laurent_range K i C
  have hTop : (⊤ : (Spec (T K)).Opens) ≤ l ⁻¹ᵁ (f ⁻¹ᵁ h) :=
    ((congrArg (fun W : (E K i).Opens => l ⁻¹ᵁ W) hRange).symm.trans l.preimage_opensRange).ge
  have hR : Set.range (l ≫ f) ⊆ Set.range h.ι := by
    rintro x ⟨z,rfl⟩
    have hz : l z ∈ f ⁻¹ᵁ h := hRange.le (Scheme.Hom.mem_opensRange.mpr ⟨z,rfl⟩)
    refine ⟨⟨f (l z),hz⟩,?_⟩
    exact (Scheme.Hom.comp_apply l f z).symm
  let m := IsOpenImmersion.lift h.ι (l ≫ f) hR
  have hm : m ≫ h.ι = l ≫ f := IsOpenImmersion.lift_fac _ _ _
  let _ : IsOpenImmersion (originalCobleOldActualSeparatorLeftArrow K (C.index 0) C.sep) :=
    originalCobleOldActualSeparatorLeftArrow_openImmersion K (C.index 0) C.sep
  let _ : IsOpenImmersion (j K) := originalCobleOldLeftEmbedding_isOpenImmersion K
  let _ : IsOpenImmersion (a K i C) := inferInstanceAs (IsOpenImmersion
    (originalCobleOldActualSeparatorLeftArrow K (C.index 0) C.sep ≫ j K))
  have hOver : m ≫ u = L K ≫ Spec.map (q K i C) := by
    apply (cancel_mono (a K i C)).mp
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun g => m ≫ g) hu).trans
        (hm.trans (original_coble_whole_old_Ei_Laurent_over_actual_first_separator K i C)))
  have hRead : originalCobleWholeOldEiNativeLaurentRead K i C (f.app h r) =
      (Scheme.ΓSpecIso (T K)).hom (m.appTop (h.topIso.inv r)) :=
    (original_coble_whole_old_Ei_native_Laurent_read_apply K i C (f.app h r) hTop).trans
      (actual_affine_read_pullback_through_open_top_lift f h l m hm hTop r)
  let z := w K i C
  have hr₀ : h.topIso.inv r = u.appTop ((Scheme.ΓSpecIso (B K i C)).inv z) := hr
  have hmRead : m.appTop (h.topIso.inv r) =
      (L K ≫ Spec.map (q K i C)).appTop ((Scheme.ΓSpecIso (B K i C)).inv z) := by
    exact (congrArg m.appTop hr₀).trans
      ((ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop m u)
        ((Scheme.ΓSpecIso (B K i C)).inv z)).symm.trans
        (congrArg (fun b : Spec (T K) ⟶ Spec (B K i C) =>
           b.appTop ((Scheme.ΓSpecIso (B K i C)).inv z)) hOver))
  have hz : (q K i C).hom z = (Polynomial.X : Polynomial K) := C.ratio 0
  exact hRead.trans ((congrArg (Scheme.ΓSpecIso (T K)).hom hmRead).trans
    ((actual_Laurent_Spec_coefficient_composite K i C z).trans
      (congrArg (algebraMap (Polynomial K) (standardBinaryLaurentRing K)) hz)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
