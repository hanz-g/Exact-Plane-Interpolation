import EPIPaperISexticOriginalCobleCubicGammaASameSeparatorCutRead
import EPIPaperISexticOriginalCobleCubicGammaAExactPairedCancellation
import EPIPaperISexticOriginalCobleCubicSameChosenPassesOtherMarks
import EPIPaperISexticOriginalCobleCubicOldSeparatorResidue
import EPICobleCubicResidualUnitCancellation

/-! On each actual selected old chart over any of the other nine marks,
remove exactly the native exceptional radius from the same chosen
cubic. The residual is a unit on the same actual localized Γ_A. The
formal curve map and plane coefficient map are retained. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII EPIOneMarkedRees EPI.CobleReesSeparatorCut
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev I := OriginalCobleOldCoordinateCenter K
private abbrev F := originalCobleAffineNormalizationFromPlane K
private abbrev m (j : Fin 10) := originalCobleAffineOrderedMark K j

theorem original_coble_other_mark_same_cubic_residual_unit_on_actual_GammaA
    (i : ActualE0PairIndex) (p : planeGrade K 3) (k : K) (hk : k ≠ 0)
    (hc : originalCobleCubicDehomPullback K p =
      Polynomial.C k * originalCobleCubicOtherBranchProduct K i)
    (l : Fin 10) (hli : originalCobleFinTenOrder l ≠ i)
    (b : Fin 2) (σ : Poly₂ K) (t : Fin 2 → actualReesIndex (I K))
    (hσ : σ ≠ 0) (ht : ∀ j, (t j).val = σ * markedGenerator (m K l) j)
    (hI : (I K).map (algebraMap (Poly₂ K) (Localization.Away σ)) =
      (markedIdeal (m K l)).map (algebraMap (Poly₂ K) (Localization.Away σ)))
    (hKeep : IsCoprime (markedIdeal (m K l)) (Ideal.span (Set.singleton σ))) :
    let C := Cut (I K) (t b) σ
    let c := coefficient (I K) (t b) σ
    let u := c (t b).val
    ∃ (s : actualReesIndex (I K)) (hs : F K s.val ≠ 0)
      (hsI : (I K).map (F K) = Ideal.span (Set.singleton (F K s.val))),
    let r := originalCobleActualGammaA_oldReesRatio K s (t b) hs hsI
    let A := Localization.Away (r * F K σ)
    ∃ (φ : C →+* A) (d : C),
      c (originalCobleCubicOnOldAffinePlane K p) = u*d ∧ IsUnit (φ d) ∧
      Spec.map (CommRingCat.ofHom φ) ≫
        (originalCobleOldActualSeparatorLeftArrow K (t b) σ ≫ originalCobleOldLeftEmbedding K) =
       Spec.map (CommRingCat.ofHom (algebraMap (SrcA K) A)) ≫
         (originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformInclusion K) := by
  let C := Cut (I K) (t b) σ
  let c : Poly₂ K →+* C := coefficient (I K) (t b) σ
  let u := c (t b).val
  let a := originalCobleCubicOnOldAffinePlane K p
  have hZero := original_same_exact_cubic_passes_each_other_mark K i (originalCobleFinTenOrder l) p k hli hc
  obtain ⟨_,_,hDvd⟩ := originalCobleCubicReadModuloSameExceptionalRadius K p l b σ t hσ ht hI hKeep
  obtain ⟨d,hd⟩ := hDvd.mpr hZero
  obtain ⟨s,hs,hsI,hsP,_⟩ := originalCobleCanonicalA_admits_twenty_factor_chart K
  let r := originalCobleActualGammaA_oldReesRatio K s (t b) hs hsI
  let A := Localization.Away (r * F K σ)
  let j : SrcA K →+* A := algebraMap (SrcA K) A
  let P := F K s.val
  let Q := actualAChartXZPolynomial K (originalCobleCubicSelectedPairFactor K i)
  let δ := originalCobleCubicActualFiniteAdenominator K
  let k₀ := algebraMap K (SrcA K) k
  obtain ⟨φ,hCoeff,⟨ρ,hρ⟩,hGeom⟩ :=
    original_Coble_GammaA_same_selected_cut_coefficient_and_radius K s (t b) σ hs hsI
  let _ : IsDomain (SrcA K) := Function.Injective.isDomain
    (literalRatPointSource K) (literalRatPointSource_injective K)
  have hmem : j P ∈ (nonZeroDivisors (SrcA K)).map j :=
    ⟨P,isRegular_iff_mem_nonZeroDivisors.mp (IsRegular.of_ne_zero hs),rfl⟩
  have hP : IsRegular (j P) := isRegular_iff_mem_nonZeroDivisors.mpr
    ((IsLocalization.map_nonZeroDivisors_le (Submonoid.powers (r * F K σ)) A) hmem)
  have hk₀ : IsUnit (j k₀) := (isUnit_iff_ne_zero.mpr hk).map (j.comp (algebraMap K (SrcA K)))
  have hRead : φ (c a) = j (F K a) := RingHom.congr_fun hCoeff a
  have hClear : Q * δ^3 * F K a = k₀ * P :=
    (original_coble_cubic_exact_paired_cancellation_on_GammaA K i p k hc).trans
      (congrArg (fun z : SrcA K => k₀*z) hsP.symm)
  have hClear' : j Q * (j δ)^3 * φ (c a) = (j k₀) * j P := by
    rw [hRead]
    simpa only [map_mul,map_pow] using congrArg j hClear
  have hUnit : IsUnit (φ d) :=
    EPI.CobleCubicResidualUnitCancellation.residual_isUnit_of_same_principal_curve_factor
      φ u d (c a) (j P) (j Q) (j δ) (j k₀) ρ hd hρ hP hk₀ hClear'
  exact ⟨s,hs,hsI,φ,d,hd,hUnit,hGeom⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
