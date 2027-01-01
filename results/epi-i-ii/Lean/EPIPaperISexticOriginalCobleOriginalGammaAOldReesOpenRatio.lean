import EPIPaperISexticOriginalCobleActualGammaCanonicalAQuotientBridge
import EPIPaperISexticOriginalOldReesRatioPreimage
import EPIPaperICobleSecondBlowupNativeOverlap

/-! On the actual original canonical Γ_A chart, the inverse-image of any
old left Rees chart is the principal open of the true conductor-chart
ratio. Its denominator times the ratio is exactly the image numerator. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] actual_old_Rees_glued_chart_isOpenImmersion
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev J := OriginalCobleOldCoordinateCenter K
variable (s t : actualReesIndex (J K))
variable (hn : originalCobleAffineNormalizationFromPlane K s.val ≠ 0)
variable (hp : (J K).map (originalCobleAffineNormalizationFromPlane K) =
  Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K s.val)))

abbrev originalCobleActualGammaA_oldReesRatio : SrcA K :=
  originalCobleConductorReesChartRingHom K s hn hp (reesChartRatio (J K) s t)

theorem originalCobleActualGammaA_oldReesRatio_mul :
    originalCobleAffineNormalizationFromPlane K s.val *
      originalCobleActualGammaA_oldReesRatio K s t hn hp =
    originalCobleAffineNormalizationFromPlane K t.val := by
  let r := reesChartRatio (J K) s t
  let a : Poly₂ K →+* actualReesChart (J K) s := algebraMap _ _
  let φ := originalCobleConductorReesChartRingHom K s hn hp
  let F := originalCobleAffineNormalizationFromPlane K
  have h (b : Poly₂ K) : φ (a b) = F b :=
    RingHom.congr_fun (originalCobleConductorReesChartRingHom_coeff K s hn hp) b
  calc
    _ = φ (a s.val) * φ r := congrArg (fun z : SrcA K => z*φ r) (h s.val).symm
    _ = φ (a s.val*r) := (map_mul φ _ _).symm
    _ = φ (a t.val) := congrArg (fun z => φ z) (cobleSecondNativeChart_ratio_relation (J K) s t)
    _ = _ := h t.val

theorem originalCobleActualGammaA_oldReesOpen_preimage :
    (originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformInclusion K) ⁻¹ᵁ
      (originalCobleOldReesAffineToGlued K t).opensRange =
      PrimeSpectrum.basicOpen (originalCobleActualGammaA_oldReesRatio K s t hn hp) := by
  let φ := CommRingCat.ofHom (originalCobleConductorReesChartRingHom K s hn hp)
  let f := Spec.map φ
  let a := originalCobleOldReesAffineToGlued K s
  let V := (originalCobleOldReesAffineToGlued K t).opensRange
  let ι := originalCobleActualStrictTransformInclusion K
  let g := originalCobleGammaConormalAChart K
  let W : (Spec (CommRingCat.of (actualReesChart (J K) s))).Opens :=
    PrimeSpectrum.basicOpen (reesChartRatio (J K) s t)
  have h : f ≫ a = g ≫ ι := (originalCobleActualGammaCanonicalA_native_carte K s hn hp).w
  have e₁ : (g ≫ ι) ⁻¹ᵁ V = (f ≫ a) ⁻¹ᵁ V := congrArg (fun z => z ⁻¹ᵁ V) h.symm
  have e₂ : (f ≫ a) ⁻¹ᵁ V = f ⁻¹ᵁ (a ⁻¹ᵁ V) := Scheme.Hom.comp_preimage f a V
  have e₃ : f ⁻¹ᵁ (a ⁻¹ᵁ V) = f ⁻¹ᵁ W :=
    congrArg (fun O => f ⁻¹ᵁ O) (actual_old_Rees_overlap_preimage_ratio K s t)
  have e₄ : f ⁻¹ᵁ W =
      (PrimeSpectrum.basicOpen (φ (reesChartRatio (J K) s t)) :
        (Spec (CommRingCat.of (SrcA K))).Opens) :=
    SpecMap_preimage_basicOpen φ (reesChartRatio (J K) s t)
  exact e₁.trans (e₂.trans (e₃.trans e₄))

end EPIPaperISexticProj.E0AlgebraicSpecialization
