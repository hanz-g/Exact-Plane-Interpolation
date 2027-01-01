import EPIPaperISexticOriginalCobleOriginalGammaAOldChartPlaneReadback
import EPIPaperISexticOriginalCobleOldActualSeparatorLeftArrow

/-! The entire preimage in the true Γ_A of the actual old selected
separator open is the principal open of the original Rees ratio times
the original separator. Thus the ring used for the residual-unit
calculation covers every true Γ_A point of that selected chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory TopologicalSpace BiranII EPI.CobleReesSeparatorCut
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] actual_old_Rees_glued_chart_isOpenImmersion
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev I := OriginalCobleOldCoordinateCenter K
private abbrev F := originalCobleAffineNormalizationFromPlane K

theorem original_coble_actual_GammaA_selected_separator_preimage
    (s t : actualReesIndex (I K)) (σ : Poly₂ K) (hs : F K s.val ≠ 0)
    (hI : (I K).map (F K) = Ideal.span (Set.singleton (F K s.val))) :
    let g := originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformInclusion K
    g ⁻¹ᵁ (originalCobleOldSeparatorAffineOpen K t σ).val =
      PrimeSpectrum.basicOpen (originalCobleActualGammaA_oldReesRatio K s t hs hI * F K σ) := by
  let S := Spec (CommRingCat.of (SrcA K))
  let B := CommRingCat.of (actualReesChart (I K) t)
  let C := CommRingCat.of (Cut (I K) t σ)
  let g := originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformInclusion K
  let k := originalCobleOldReesAffineToGlued K t
  let n : Spec C ⟶ Spec B := Spec.map (CommRingCat.ofHom (includeChart (I K) t σ))
  let a : Spec C ⟶ OriginalCobleGluedOldArm K := n ≫ k
  let V : S.Opens := g ⁻¹ᵁ k.opensRange
  let r := originalCobleActualGammaA_oldReesRatio K s t hs hI
  let β := CommRingCat.ofHom (algebraMap (Poly₂ K) (actualReesChart (I K) t))
  let φ := CommRingCat.ofHom (F K)
  let W := (originalCobleOldSeparatorAffineOpen K t σ).val
  let _ : IsOpenImmersion n := Scheme.isOpenImmersion_SpecMap_localizationAway
    (R := B) (β.hom σ)
  let _ : IsOpenImmersion a := IsOpenImmersion.comp n k
  have hV : V = PrimeSpectrum.basicOpen r := originalCobleActualGammaA_oldReesOpen_preimage K s t hs hI
  have hW : a.opensRange = W := originalCobleOldSeparatorAffineOpen_range K t σ
  have hN : n.opensRange = PrimeSpectrum.basicOpen (β.hom σ) :=
    Scheme.Hom.opensRange_localizationAway (R := B) (β.hom σ)
  obtain ⟨χ,hχ,hB⟩ := originalCobleActualGammaA_oldChartPlane_readback K s t hs hI
  let D : (Spec (CommRingCat.of (Poly₂ K))).Opens := PrimeSpectrum.basicOpen σ
  have hxopen : χ ⁻¹ᵁ n.opensRange = V.ι ⁻¹ᵁ PrimeSpectrum.basicOpen (F K σ) := by
    calc
      _ = χ ⁻¹ᵁ PrimeSpectrum.basicOpen (β.hom σ) := congrArg (fun O => χ ⁻¹ᵁ O) hN
      _ = χ ⁻¹ᵁ ((Spec.map β) ⁻¹ᵁ D) :=
        congrArg (fun O => χ ⁻¹ᵁ O) (SpecMap_preimage_basicOpen β σ).symm
      _ = (χ ≫ Spec.map β) ⁻¹ᵁ D := (Scheme.Hom.comp_preimage _ _ _).symm
      _ = (V.ι ≫ Spec.map φ) ⁻¹ᵁ D := congrArg (fun b => b ⁻¹ᵁ D) hB
      _ = V.ι ⁻¹ᵁ ((Spec.map φ) ⁻¹ᵁ D) := Scheme.Hom.comp_preimage _ _ _
      _ = _ := congrArg (fun O => V.ι ⁻¹ᵁ O) (SpecMap_preimage_basicOpen φ σ)
  have htest (x : V) : χ x ∈ n.opensRange ↔ V.ι x ∈ PrimeSpectrum.basicOpen (F K σ) :=
    ((Scheme.Hom.mem_preimage χ).symm.trans
      (Iff.of_eq (congrArg (fun O : V.toScheme.Opens => x ∈ O) hxopen))).trans
      (Scheme.Hom.mem_preimage V.ι)
  change g ⁻¹ᵁ W = PrimeSpectrum.basicOpen (r * F K σ)
  rw [PrimeSpectrum.basicOpen_mul, ← hV]
  ext x
  change x ∈ g ⁻¹ᵁ W ↔ x ∈ V ∧ x ∈ PrimeSpectrum.basicOpen (F K σ)
  rw [← hW]
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := Scheme.Hom.mem_opensRange.mp ((Scheme.Hom.mem_preimage g).mp hx)
    have hy' : k (n y) = g x := hy
    have hv : x ∈ V := (Scheme.Hom.mem_preimage g).mpr (Scheme.Hom.mem_opensRange.mpr ⟨n y,hy'⟩)
    let z : V := ⟨x,hv⟩
    have hz : k (χ z) = g x := congrArg (fun h : V.toScheme ⟶ OriginalCobleGluedOldArm K => h z) hχ
    have hu : χ z = n y := k.isOpenEmbedding.injective (hz.trans hy'.symm)
    refine ⟨hv,(htest z).mp ?_⟩
    exact Scheme.Hom.mem_opensRange.mpr ⟨y,hu.symm⟩
  · rintro ⟨hx,hσ⟩
    let z : V := ⟨x,hx⟩
    have hz : k (χ z) = g x := congrArg (fun h : V.toScheme ⟶ OriginalCobleGluedOldArm K => h z) hχ
    obtain ⟨y,hy⟩ := Scheme.Hom.mem_opensRange.mp ((htest z).mpr hσ)
    exact (Scheme.Hom.mem_preimage g).mpr
      (Scheme.Hom.mem_opensRange.mpr ⟨y,(congrArg k hy).trans hz⟩)

end EPIPaperISexticProj.E0AlgebraicSpecialization
