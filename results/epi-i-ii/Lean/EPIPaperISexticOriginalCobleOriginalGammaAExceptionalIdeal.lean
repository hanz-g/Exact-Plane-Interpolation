import EPIPaperISexticOriginalCobleNormalizationOriginalProj
import EPIPaperISexticOriginalCobleExceptionalOffCenter
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! Take the true ideal image of the original old exceptional divisor on
the canonical A chart of the original Γ. Its source arrow is the literal
Proj away inclusion followed by the original over-Q Γ isomorphism. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIPaperI.ActualPlaneChartZero.NativeScheme (originalPlane affinePlane parameterization)
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open TwoOpenBase A743
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalX₀CoverParameterization_openImmersion
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalCobleGammaConormalAChart :
    Spec (CommRingCat.of (SrcA K)) ⟶ OriginalCobleActualStrictTransform K :=
  literalSourceChartInclusion K 0 ≫ (originalCobleStrictTransformIsoSource K).inv

theorem originalCobleGammaConormalAChart_isOpenImmersion :
    IsOpenImmersion (originalCobleGammaConormalAChart K) := by
  let e := originalCobleStrictTransformIsoSource K
  let a := literalSourceChartInclusion K 0
  have ha : IsOpenImmersion a := literalSourceChartInclusion_isOpenImmersion K 0
  let _ : IsIso e.inv := e.isIso_inv
  have hb : IsOpenImmersion e.inv := IsOpenImmersion.of_isIso e.inv
  exact @IsOpenImmersion.comp _ _ _ a e.inv ha hb

theorem originalCobleGammaConormalAChart_over_original_plane :
    (originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformInclusion K) ≫
      originalCobleGluedOldProjection K =
    Spec.map (CommRingCat.ofHom ((actualImageFactorRing K).comp
      (originalCobleAffinePlaneQuotient K))) ≫ parameterization K := by
  let e := originalCobleStrictTransformIsoSource K
  let a := literalSourceChartInclusion K 0
  let F := literalSexticOriginalToQuotient K
  let i := originalCobleActualStrictTransformInclusion K
  let k := literalSexticOriginalQuotientToPlane K
  let h := originalCobleActualStrictTransformToCurve K
  let q := originalCobleAffinePlaneQuotient K
  let p := originalCobleGluedOldProjection K
  let r := actualImageFactorRing K
  let v := parameterization K
  let g := originalCobleGammaConormalAChart K
  have he : e.hom ≫ F = h := originalCobleStrictTransformIsoSource_over_curve K
  have hi : e.inv ≫ h = F :=
    (congrArg (fun z => e.inv ≫ z) he.symm).trans (e.inv_hom_id_assoc F)
  have hx : a ≫ F = Spec.map (CommRingCat.ofHom r) ≫ originalY0SpecInclusion K :=
    (literalSexticOriginalToQuotient_chart K 0).trans (literalOriginalQ_A_chartArrow K)
  have hCurve : g ≫ h = Spec.map (CommRingCat.ofHom r) ≫ originalY0SpecInclusion K := by
    change (a ≫ e.inv) ≫ h = _
    exact (Category.assoc a e.inv h).trans ((congrArg (fun z => a ≫ z) hi).trans hx)
  have hOld : (g ≫ i) ≫ p = (g ≫ h) ≫ k :=
    (Category.assoc g i p).trans
      ((congrArg (fun z => g ≫ z) (originalCobleActualStrictTransformToCurve_over_plane K).symm).trans
        (Category.assoc g h k).symm)
  have hProj : (Spec.map (CommRingCat.ofHom r) ≫ originalY0SpecInclusion K) ≫ k =
      (Spec.map (CommRingCat.ofHom r) ≫ Spec.map (CommRingCat.ofHom q)) ≫ v :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun z => Spec.map (CommRingCat.ofHom r) ≫ z)
        (originalCobleAChart_over_originalPlane K)).trans (Category.assoc _ _ _).symm)
  have hSpec : Spec.map (CommRingCat.ofHom r) ≫ Spec.map (CommRingCat.ofHom q) =
      Spec.map (CommRingCat.ofHom (r.comp q)) :=
    (Spec.map_comp (CommRingCat.ofHom q) (CommRingCat.ofHom r)).symm
  exact hOld.trans ((congrArg (fun z => z ≫ k) hCurve).trans
    (hProj.trans (congrArg (fun z => z ≫ v) hSpec)))

private theorem oldCenter_X0_as_ofIdealTop :
    (originalCobleOldCenterIdeal K).comap (parameterization K) =
      ofIdealTop ((OriginalCobleOldCoordinateCenter K).map
        (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom) := by
  let S := affinePlane K
  let I := (originalCobleOldCenterIdeal K).comap (parameterization K)
  let J := OriginalCobleOldCoordinateCenter K
  let e := Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))
  let p := I.ideal ⟨⊤, isAffineOpen_top S⟩
  let f := e.inv.hom
  have hc : p.comap f = J :=
    originalTen_centerIdeal_X₀_eq_A743 (originalCobleOldRosterA K) (originalCobleOldRosterB K)
      (originalCobleOldCenterIdeal K) rfl
  have hf : Function.Surjective f := (ConcreteCategory.bijective_of_isIso e.inv).2
  have hp : J.map f = p :=
    (congrArg (Ideal.map f) hc).symm.trans (Ideal.map_comap_of_surjective f hf p)
  exact ((equivOfIsAffine (X := S)).symm_apply_apply I).symm.trans
    (congrArg (fun D : Ideal Γ(S,(⊤ : S.Opens)) => (ofIdealTop D : S.IdealSheafData)) hp.symm)

theorem originalCobleOldJ_on_original_normalized_A :
    ((originalCobleOldExceptionalIdeal K).comap (originalCobleActualStrictTransformInclusion K)).comap
        (originalCobleGammaConormalAChart K) =
      ofIdealTop (((OriginalCobleOldCoordinateCenter K).map
        ((actualImageFactorRing K).comp (originalCobleAffinePlaneQuotient K))).map
          (Scheme.ΓSpecIso (CommRingCat.of (SrcA K))).inv.hom) := by
  let I := originalCobleOldCenterIdeal K
  let p := originalCobleGluedOldProjection K
  let i := originalCobleActualStrictTransformInclusion K
  let g := originalCobleGammaConormalAChart K
  let j := parameterization K
  let F := CommRingCat.ofHom ((actualImageFactorRing K).comp (originalCobleAffinePlaneQuotient K))
  let J := OriginalCobleOldCoordinateCenter K
  calc
    ((I.comap p).comap i).comap g = (I.comap p).comap (g ≫ i) :=
      (comap_comp (I.comap p) g i).symm
    _ = I.comap ((g ≫ i) ≫ p) := (comap_comp I (g ≫ i) p).symm
    _ = I.comap (Spec.map F ≫ j) := congrArg (fun f => I.comap f)
      (originalCobleGammaConormalAChart_over_original_plane K)
    _ = (I.comap j).comap (Spec.map F) := comap_comp I (Spec.map F) j
    _ = (ofIdealTop (J.map (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom)).comap
        (Spec.map F) := congrArg (fun L => L.comap (Spec.map F)) (oldCenter_X0_as_ofIdealTop K)
    _ = _ := comap_ofIdealTop_map_ΓSpecIso_inv F J

end EPIPaperISexticProj.E0AlgebraicSpecialization
