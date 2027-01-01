import EPIPaperISexticOriginalCobleCubicGammaAActualSeparatorPreimage
import EPIPaperISexticOriginalCobleCubicOtherMarkNativeResidualUnit

/-! For the same chosen cubic and each other original mark, one principal
open in the actual separator chart contains its entire Γ_A intersection.
On this open the cubic divided by its single exceptional radius is a unit. -/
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
private abbrev m (l : Fin 10) := originalCobleAffineOrderedMark K l
private abbrev F := originalCobleAffineNormalizationFromPlane K

theorem original_coble_other_mark_same_cubic_residual_unit_neighbourhood_of_GammaA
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
    let a := originalCobleOldActualSeparatorLeftArrow K (t b) σ ≫ originalCobleOldLeftEmbedding K
    let g := originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformInclusion K
    ∃ d : C, c (originalCobleCubicOnOldAffinePlane K p) = c (t b).val*d ∧
      ∀ x, x ∈ g ⁻¹ᵁ (originalCobleOldSeparatorAffineOpen K (t b) σ).val →
        ∃ y : Spec (CommRingCat.of (Localization.Away d)),
          (Spec.map (CommRingCat.ofHom (algebraMap C (Localization.Away d))) ≫ a) y = g x := by
  let C := Cut (I K) (t b) σ
  let a := originalCobleOldActualSeparatorLeftArrow K (t b) σ ≫ originalCobleOldLeftEmbedding K
  let g := originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformInclusion K
  obtain ⟨s,hs,hsI,φ,d,hEq,hUnit,hGeom⟩ :=
    original_coble_other_mark_same_cubic_residual_unit_on_actual_GammaA
      K i p k hk hc l hli b σ t hσ ht hI hKeep
  let r := originalCobleActualGammaA_oldReesRatio K s (t b) hs hsI
  let A := Localization.Away (r * F K σ)
  let B := Localization.Away d
  let e : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (SrcA K)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (SrcA K) A))
  let _ : IsOpenImmersion e := Scheme.isOpenImmersion_SpecMap_localizationAway
    (R := CommRingCat.of (SrcA K)) (r * F K σ)
  have hRange : e.opensRange = g ⁻¹ᵁ (originalCobleOldSeparatorAffineOpen K (t b) σ).val := by
    exact (Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (SrcA K)) (r * F K σ)).trans
      (original_coble_actual_GammaA_selected_separator_preimage K s (t b) σ hs hsI).symm
  let q : B →+* A := IsLocalization.Away.lift d hUnit
  have hq : q.comp (algebraMap C B) = φ := IsLocalization.Away.lift_comp d hUnit
  let qS := Spec.map (CommRingCat.ofHom q)
  let ℓ := Spec.map (CommRingCat.ofHom (algebraMap C B))
  have hℓ : qS ≫ ℓ = Spec.map (CommRingCat.ofHom φ) :=
    (Spec.map_comp (CommRingCat.ofHom (algebraMap C B)) (CommRingCat.ofHom q)).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext hq))
  refine ⟨d,hEq,?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := Scheme.Hom.mem_opensRange.mp (hRange.symm ▸ hx)
  refine ⟨qS z,?_⟩
  have h :
      qS ≫ (ℓ ≫ a) = e ≫ g :=
    (Category.assoc qS ℓ a).symm.trans
      ((congrArg (fun v => v ≫ a) hℓ).trans hGeom)
  exact (congrArg (fun f => f z) h).trans (congrArg g hz)

end EPIPaperISexticProj.E0AlgebraicSpecialization
