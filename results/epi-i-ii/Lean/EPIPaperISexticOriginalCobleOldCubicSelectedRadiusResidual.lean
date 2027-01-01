import EPIPaperISexticOriginalCobleCubicSexticOldSeparatorCoefficients
import EPIPaperISexticOriginalCobleCubicGammaAResidualUnitNeighbourhood
import EPIPaperISexticOriginalCobleCubicGammaPointInSelectedCut
import EPIPaperISexticOriginalCobleOldExceptionalProductSeparatorSpec
import EPIActualAffineOpenSpecRingSpan

/-! The same foreign selected cut has the genuine old exceptional
radius and the same chosen cubic is radius times a coefficient. Its
unit-locus contains every original Γ point of this cut, not only the
closed or generic points. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIOneMarkedRees EPI.CobleReesSeparatorCut
open EPI.ActualAffineOpenSpecRingRead
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev I := OriginalCobleOldCoordinateCenter K
private abbrev π := originalCobleGluedOldProjection K
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev A (t : actualReesIndex (I K)) (s : Poly₂ K) := CommRingCat.of (Cut (I K) t s)
private abbrev V (t : actualReesIndex (I K)) (s : Poly₂ K) := originalCobleOldSeparatorAffineOpen K t s
private abbrev a (t : actualReesIndex (I K)) (s : Poly₂ K) :=
  originalCobleOldActualSeparatorLeftArrow K t s ≫ originalCobleOldLeftEmbedding K
private abbrev O := originalCobleCubicSquarePlaneOpen K 0
private abbrev m (l : Fin 10) := originalCobleAffineOrderedMark K l

theorem original_coble_old_selected_separator_radius_and_cubic_residual_neighbourhood
    (i : ActualE0PairIndex) (p : planeGrade K 3) (k : K) (hk : k ≠ 0)
    (hp : originalCobleCubicDehomPullback K p =
      Polynomial.C k * originalCobleCubicOtherBranchProduct K i)
    (l : Fin 10) (hli : originalCobleFinTenOrder l ≠ i)
    (b : Fin 2) (s : Poly₂ K) (t : Fin 2 → actualReesIndex (I K))
    (hs : s ≠ 0) (ht : ∀ j, (t j).val = s * markedGenerator (m K l) j)
    (hI : (I K).map (algebraMap (Poly₂ K) (Localization.Away s)) =
      (markedIdeal (m K l)).map (algebraMap (Poly₂ K) (Localization.Away s)))
    (hKeep : IsCoprime (markedIdeal (m K l)) (Ideal.span (Set.singleton s)))
    (hU : (V K (t b) s).val ≤ (π K) ⁻¹ᵁ O K) :
    let W := V K (t b) s
    let C := (π K).appLE (O K) W.val hU (originalCoblePlaneHomogeneousChartCoefficient K 3 p 0)
    ∃ e d : Γ(Y K,W.val), IsRegular e ∧ (J K).ideal W = Ideal.span (Set.singleton e) ∧
      C = e*d ∧
      ∀ x : OriginalCobleActualStrictTransform K, originalCobleActualStrictTransformInclusion K x ∈ W.val →
        originalCobleActualStrictTransformInclusion K x ∈ (Y K).basicOpen d := by
  let B := A K (t b) s
  let W := V K (t b) s
  let f := a K (t b) s
  let c := coefficient (I K) (t b) s
  let C := (π K).appLE (O K) W.val hU (originalCoblePlaneHomogeneousChartCoefficient K 3 p 0)
  let iΓ := originalCobleActualStrictTransformInclusion K
  let g := originalCobleGammaConormalAChart K
  let _ : IsOpenImmersion (originalCobleOldActualSeparatorLeftArrow K (t b) s) :=
    originalCobleOldActualSeparatorLeftArrow_openImmersion K (t b) s
  let _ : IsOpenImmersion (originalCobleOldLeftEmbedding K) :=
    originalCobleOldLeftEmbedding_isOpenImmersion K
  let _ : IsOpenImmersion f := inferInstanceAs (IsOpenImmersion
    (originalCobleOldActualSeparatorLeftArrow K (t b) s ≫ originalCobleOldLeftEmbedding K))
  have hRange : f.opensRange = W.val := originalCobleOldActualSeparatorLeftArrow_range_on_glued_old K (t b) s
  have hTop : (⊤ : (Spec B).Opens) ≤ f ⁻¹ᵁ W.val :=
    ((congrArg (fun U : (Y K).Opens => f ⁻¹ᵁ U) hRange).symm.trans
      f.preimage_opensRange).ge
  let E := actualAffineOpenSpecRead f W.val hRange hTop
  let e := E.symm (c (t b).val)
  have hJ : (J K).ideal W = Ideal.span (Set.singleton e) :=
    actual_affine_open_ideal_span_from_native_Spec f W hRange hTop (J K) (c (t b).val)
      (original_coble_old_exceptional_product_on_same_separator_Spec K (t b) s)
  obtain ⟨_,_,_,_,e₀,_,_,he₀,_,hJ₀,_,_,_,_,_,_⟩ :=
    originalCobleOldSelectedMarked_local_Cartier K l b (t b) s hs (ht b) hI hKeep
  obtain ⟨r,hr⟩ := Ideal.span_singleton_le_span_singleton.mp (hJ₀.symm.trans hJ).le
  have heProd : IsRegular (e*r) := hr ▸ he₀
  have he : IsRegular e := heProd.of_mul_left
  obtain ⟨d₀,hd₀,hMem₀⟩ :=
    original_coble_other_mark_same_cubic_residual_unit_neighbourhood_of_GammaA
      K i p k hk hp l hli b s t hs ht hI hKeep
  obtain ⟨d,hd,hMem⟩ := actual_affine_open_lift_Spec_residual f W.val hRange hTop d₀
  have hCC : f.appLE W.val ⊤ hTop C =
      (Scheme.ΓSpecIso B).inv.hom (c (originalCobleCubicOnOldAffinePlane K p)) :=
    (original_coble_cubic_and_F_actual_separator_coefficient K p (t b) s hU hTop).1
  have hE : E C = c (originalCobleCubicOnOldAffinePlane K p) :=
    (actual_affine_open_Spec_read_apply f W.val hRange hTop C).trans
      ((congrArg (Scheme.ΓSpecIso B).hom.hom hCC).trans (Iso.inv_hom_id_apply _ _))
  have hEd : E d = d₀ := hd
  have hEe : E e = c (t b).val := E.apply_symm_apply _
  have hProd : E (e*d) = c (t b).val*d₀ :=
    (map_mul E _ _).trans (congrArg₂ (· * ·) hEe hEd)
  refine ⟨e,d,he,hJ,E.injective (hE.trans (hd₀.trans hProd.symm)),?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := original_coble_actual_Gamma_point_on_selected_cut_comes_from_GammaA K (t b) s x hx
  have hY : y ∈ (g ≫ iΓ) ⁻¹ᵁ W.val := by
    change iΓ (g y) ∈ W.val
    exact hy.symm ▸ hx
  obtain ⟨z,hz⟩ := hMem₀ y hY
  have hz' : (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away d₀))) ≫ f) z =
      iΓ x := hz.trans (congrArg iΓ hy)
  exact hz' ▸ hMem z

end EPIPaperISexticProj.E0AlgebraicSpecialization
