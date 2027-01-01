import EPIPaperISexticOriginalCobleOriginalGammaCanonicalConductorAChart
import EPIPaperISexticOriginalCobleOldActualSeparatorLeftArrow

/-! Every point of the original Γ lying on a genuine old selected cut
comes from the actual canonical normalized affine Γ_A. This uses the
true Γ-to-left-arm Cartesian square, not a closed-point check. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev I := OriginalCobleOldCoordinateCenter K

theorem original_coble_actual_Gamma_point_on_selected_cut_comes_from_GammaA
    (t : actualReesIndex (I K)) (s : Poly₂ K) (x : OriginalCobleActualStrictTransform K)
    (hx : originalCobleActualStrictTransformInclusion K x ∈
      (originalCobleOldSeparatorAffineOpen K t s).val) :
    ∃ y : Spec (CommRingCat.of (SrcA K)), originalCobleGammaConormalAChart K y = x := by
  let b := originalCobleOldLeftEmbedding K
  let i := originalCobleActualStrictTransformInclusion K
  let f := originalCobleOldActualSeparatorLeftArrow K t s
  let g := originalCobleGammaConormalAChart K
  let _ : IsOpenImmersion f := originalCobleOldActualSeparatorLeftArrow_openImmersion K t s
  let _ : IsOpenImmersion b := originalCobleOldLeftEmbedding_isOpenImmersion K
  have hb : (f ≫ b).opensRange = (originalCobleOldSeparatorAffineOpen K t s).val :=
    originalCobleOldActualSeparatorLeftArrow_range_on_glued_old K t s
  obtain ⟨p,hp⟩ := Scheme.Hom.mem_opensRange.mp (hb.symm ▸ hx)
  obtain ⟨a,ha,hA,_,_⟩ := originalCobleCanonicalA_admits_twenty_factor_chart K
  let m := originalCobleConductorNormalizationToLeft K a ha hA
  have h := originalCobleConductorNormalizationToStrictTransform_left_cartesian K a ha hA
  have hG : originalCobleConductorNormalizationToStrictTransform K a ha hA = g :=
    originalCobleConductorNormalizationToStrictTransform_eq_canonicalA K a ha hA
  have H : IsPullback g m i b :=
    ((congrArg (fun G => IsPullback m G b i) hG).mp h).flip
  have heq : i x = b (f p) := hp.symm
  obtain ⟨z,hz,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := i) (g := b) x (f p) heq
  let e := H.isoPullback
  have he : e.inv ≫ g = pullback.fst i b :=
    (congrArg (fun u => e.inv ≫ u) H.isoPullback_hom_fst.symm).trans
      (e.inv_hom_id_assoc _)
  exact ⟨e.inv z,(congrArg (fun a => a z) he).trans hz⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
