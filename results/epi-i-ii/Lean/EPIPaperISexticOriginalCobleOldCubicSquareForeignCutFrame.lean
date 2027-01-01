import EPIPaperISexticOriginalCobleOldCubicSelectedRadiusResidual
import EPIPaperISexticOriginalCobleSexticFrameGeneratesActualTotalIdeal
import EPIPaperISexticOriginalCobleOldGammaTwiceExceptionalCutIdeal
import EPIActualAffineSquareFractionRefinement

/-! Every point of the original Γ in a foreign marked separator has
an actual affine neighbourhood where F/C² regularly generates the
true Γ+2E_i ideal, for the same original cubic and original F. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite BiranII
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIOneMarkedRees EPI.ActualAffineSquareFractionRefinement
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev I := OriginalCobleOldCoordinateCenter K
private abbrev π := originalCobleGluedOldProjection K
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev D' (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev V (t : actualReesIndex (I K)) (s : Poly₂ K) := originalCobleOldSeparatorAffineOpen K t s
private abbrev O := originalCobleCubicSquarePlaneOpen K 0
private abbrev m (l : Fin 10) := originalCobleAffineOrderedMark K l
private abbrev C (p : planeGrade K 3) (W : (Y K).affineOpens) (h : W.val ≤ (π K) ⁻¹ᵁ O K) :=
  (π K).appLE (O K) W.val h (originalCoblePlaneHomogeneousChartCoefficient K 3 p 0)
private abbrev F (W : (Y K).affineOpens) (h : W.val ≤ (π K) ⁻¹ᵁ O K) :=
  (π K).appLE (O K) W.val h
    (originalCoblePlaneHomogeneousChartCoefficient K 6 (originalCobleSexticDegreeSixNumerator K) 0)

theorem original_coble_old_cubic_square_fraction_at_Gamma_point_on_foreign_cut
    (i l : Fin 10) (hli : l ≠ i)
    (p : planeGrade K 3) (k : K) (hk : k ≠ 0)
    (hp : originalCobleCubicDehomPullback K p =
      Polynomial.C k * originalCobleCubicOtherBranchProduct K (originalCobleFinTenOrder i))
    (b : Fin 2) (s : Poly₂ K) (t : Fin 2 → actualReesIndex (I K))
    (hs : s ≠ 0) (ht : ∀ j, (t j).val = s * markedGenerator (m K l) j)
    (hI : (I K).map (algebraMap (Poly₂ K) (Localization.Away s)) =
      (markedIdeal (m K l)).map (algebraMap (Poly₂ K) (Localization.Away s)))
    (hKeep : IsCoprime (markedIdeal (m K l)) (Ideal.span (Set.singleton s)))
    (hEx : s ∈ markedIdeal (m K i))
    (x : OriginalCobleActualStrictTransform K)
    (hx : originalCobleActualStrictTransformInclusion K x ∈ (V K (t b) s).val) :
    ∃ (W : (Y K).affineOpens) (_ : originalCobleActualStrictTransformInclusion K x ∈ W.val)
      (hW : W.val ≤ (π K) ⁻¹ᵁ O K),
      ∃ w : Γ(Y K,W.val), IsRegular ((C K p W hW)^2) ∧ IsRegular w ∧
        (D' K i).ideal W = Ideal.span (Set.singleton w) ∧ (C K p W hW)^2*w = F K W hW := by
  let U := V K (t b) s
  have hU : U.val ≤ (π K) ⁻¹ᵁ O K :=
    original_coble_same_separator_principal_open_is_over_actual_plane_A K (t b) s
  have hli' : originalCobleFinTenOrder l ≠ originalCobleFinTenOrder i :=
    fun he => hli (originalCobleFinTenOrder.injective he)
  obtain ⟨e,d,he,hJ,hC,hMem⟩ :=
    original_coble_old_selected_separator_radius_and_cubic_residual_neighbourhood
      K (originalCobleFinTenOrder i) p k hk hp l hli' b s t hs ht hI hKeep hU
  obtain ⟨_,_,_,_,_,g,_,_,hg,_,hG,_,_,_,_,_⟩ :=
    originalCobleOldSelectedMarked_local_Cartier K l b (t b) s hs (ht b) hI hKeep
  have hD : (D' K i).ideal U = Ideal.span (Set.singleton g) :=
    (original_coble_old_Gamma_twice_exceptional_eq_Gamma_on_other_cut K i (t b) s hEx).trans hG
  have hSpan : Ideal.span (Set.singleton (F K U hU)) =
      Ideal.span (Set.singleton (e^2*g)) := by
    have hTotal := (original_coble_actual_old_total_sextic_ideal_generated_by_F_frame K 0 U hU).symm.trans
      (congrArg (fun A : (Y K).IdealSheafData => A.ideal U)
        (originalCobleOld_total_sextic_eq_exceptional_sq_strict K))
    have hProd : ((J K)^2 * D K).ideal U = (J K).ideal U ^ 2 * (D K).ideal U := rfl
    have hMul : (J K).ideal U ^ 2 * (D K).ideal U =
        Ideal.span (Set.singleton (e^2*g)) :=
      (congrArg₂ (fun A B : Ideal Γ(Y K,U.val) => A^2*B) hJ hG).trans
        ((congrArg (fun A : Ideal Γ(Y K,U.val) => A * Ideal.span (Set.singleton g))
          (Ideal.span_singleton_pow e 2)).trans (Ideal.span_singleton_mul_span_singleton (e^2) g))
    exact hTotal.trans (hProd.trans hMul)
  let W := denominatorAffineOpen U d
  let hWU : W.val ≤ U.val := (Y K).basicOpen_le d
  let hW := hWU.trans hU
  let q := restrictRing hWU
  let c := C K p U hU
  let f := F K U hU
  have hxW : originalCobleActualStrictTransformInclusion K x ∈ W.val := hMem x hx
  have hc : q c = C K p W hW := ConcreteCategory.congr_hom
    ((π K).appLE_map hU (homOfLE hWU).op) (originalCoblePlaneHomogeneousChartCoefficient K 3 p 0)
  have hf : q f = F K W hW := ConcreteCategory.congr_hom
    ((π K).appLE_map hU (homOfLE hWU).op)
    (originalCoblePlaneHomogeneousChartCoefficient K 6 (originalCobleSexticDegreeSixNumerator K) 0)
  have hcRegular : IsRegular (q c) := by
    have hqC : q c = q e*q d := (congrArg q hC).trans (map_mul q _ _)
    have he' : IsRegular (q e) := actual_regular_restrict_affine hWU he
    have hd' : IsUnit (q d) := actual_unit_on_affine_below_denominator d (V := W) le_rfl
    exact hqC.symm ▸ he'.mul hd'.isRegular
  obtain ⟨w,hw,_⟩ := actual_cubic_square_fraction_on_affines_below_denominator
    (V := W) (D' K i) f c e d g hC hSpan hD he hg le_rfl
  have hwEq : (C K p W hW)^2*w = F K W hW :=
    (congrArg (fun z : Γ(Y K,W.val) => z^2*w) hc).symm.trans (hw.1.trans hf)
  exact ⟨W,hxW,hW,w,hc ▸ hcRegular.pow 2,hw.2.1,hw.2.2,hwEq⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
