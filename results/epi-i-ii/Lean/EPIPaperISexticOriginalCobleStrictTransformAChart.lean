import EPIPaperISexticOriginalCobleConductorLeftKernel
import EPIPaperISexticOriginalCobleConductorGenerator

/-! Restriction of the genuine schematic strict-transform projection to the
original A chart of the original sextic. The canonical source on this chart
is the old normalization ring, with its exact affine normalization map. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open TwoOpenRees TwoOpenRelativeGlue
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable (t : actualReesIndex (OriginalCobleOldCoordinateCenter K))
variable (hn : originalCobleAffineNormalizationFromPlane K t.val ≠ 0)
variable (hp : (OriginalCobleOldCoordinateCenter K).map (originalCobleAffineNormalizationFromPlane K) =
  Ideal.span {originalCobleAffineNormalizationFromPlane K t.val})

private theorem conductorToLeft_ker_pullback :
    (originalCobleActualStrictTransformInclusion K).ker.comap (originalCobleOldLeftEmbedding K) =
      (originalCobleConductorNormalizationToLeft K t hn hp).ker := by
  let I := originalCobleStrictTransformIdeal K
  let b := originalCobleOldLeftEmbedding K
  let i := originalCobleActualStrictTransformInclusion K
  have hi : i.ker = I := I.ker_subschemeι
  exact (congrArg (fun J : (OriginalCobleGluedOldArm K).IdealSheafData => J.comap b) hi).trans
    (originalCobleConductorLeft_kernel_eq_strict_restriction K t hn hp)

private theorem conductorToStrictTransform_le :
    (originalCobleActualStrictTransformInclusion K).ker ≤
      (originalCobleConductorNormalizationToLeft K t hn hp ≫ originalCobleOldLeftEmbedding K).ker := by
  let b := originalCobleOldLeftEmbedding K
  let i := originalCobleActualStrictTransformInclusion K
  let a := originalCobleConductorNormalizationToLeft K t hn hp
  exact (i.ker.le_map_comap b).trans_eq
    ((congrArg (fun J : (OriginalCobleOldLeftReesArm K).IdealSheafData => J.map b)
      (conductorToLeft_ker_pullback K t hn hp)).trans (Scheme.Hom.ker_comp a b).symm)

def originalCobleConductorNormalizationToStrictTransform :
    Spec (CommRingCat.of (SrcA K)) ⟶ OriginalCobleActualStrictTransform K := by
  let i := originalCobleActualStrictTransformInclusion K
  let _ : IsClosedImmersion i := inferInstanceAs
    (IsClosedImmersion (originalCobleStrictTransformIdeal K).subschemeι)
  exact IsClosedImmersion.lift i
    (originalCobleConductorNormalizationToLeft K t hn hp ≫ originalCobleOldLeftEmbedding K)
    (conductorToStrictTransform_le K t hn hp)

theorem originalCobleConductorNormalizationToStrictTransform_over_left :
    originalCobleConductorNormalizationToStrictTransform K t hn hp ≫
      originalCobleActualStrictTransformInclusion K =
    originalCobleConductorNormalizationToLeft K t hn hp ≫ originalCobleOldLeftEmbedding K := by
  let i := originalCobleActualStrictTransformInclusion K
  let _ : IsClosedImmersion i := inferInstanceAs
    (IsClosedImmersion (originalCobleStrictTransformIdeal K).subschemeι)
  exact IsClosedImmersion.lift_fac i _ (conductorToStrictTransform_le K t hn hp)

theorem originalCobleConductorNormalizationToStrictTransform_left_cartesian :
    IsPullback (originalCobleConductorNormalizationToLeft K t hn hp)
      (originalCobleConductorNormalizationToStrictTransform K t hn hp)
      (originalCobleOldLeftEmbedding K) (originalCobleActualStrictTransformInclusion K) := by
  let a := originalCobleConductorNormalizationToLeft K t hn hp
  let i := originalCobleActualStrictTransformInclusion K
  let g := originalCobleConductorNormalizationToStrictTransform K t hn hp
  let b := originalCobleOldLeftEmbedding K
  let _ : IsClosedImmersion a := originalCobleConductorNormalizationToLeft_isClosedImmersion K t hn hp
  let _ : IsClosedImmersion i := inferInstanceAs
    (IsClosedImmersion (originalCobleStrictTransformIdeal K).subschemeι)
  exact isPullback_of_isClosedImmersion a i g b
    (originalCobleConductorNormalizationToStrictTransform_over_left K t hn hp).symm
    (conductorToLeft_ker_pullback K t hn hp)

theorem originalCobleStrictTransform_A_cartesian :
    IsPullback (Spec.map (CommRingCat.ofHom (actualImageFactorRing K)))
      (originalCobleConductorNormalizationToStrictTransform K t hn hp)
      (originalY0SpecInclusion K) (originalCobleActualStrictTransformToCurve K) := by
  let B := Spec (CommRingCat.of (SrcA K))
  let A := Spec (CommRingCat.of (AffineImageRing K))
  let Γ := OriginalCobleActualStrictTransform K
  let X := affinePlane K
  let P := originalPlane K
  let Q := LiteralSexticQuotientProj K
  let a := originalCobleConductorNormalizationToLeft K t hn hp
  let b := originalCobleOldLeftEmbedding K
  let i := originalCobleActualStrictTransformInclusion K
  let g : B ⟶ Γ := originalCobleConductorNormalizationToStrictTransform K t hn hp
  let h : Γ ⟶ Q := originalCobleActualStrictTransformToCurve K
  let q : Q ⟶ P := literalSexticOriginalQuotientToPlane K
  let p := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)
  let π := originalCobleGluedOldProjection K
  let φ : X ⟶ P := parameterization K
  let s : A ⟶ Q := originalY0SpecInclusion K
  let f : B ⟶ A := Spec.map (CommRingCat.ofHom (actualImageFactorRing K))
  let ρ : A ⟶ X := Spec.map (CommRingCat.ofHom (originalCobleAffinePlaneQuotient K))
  let _ : IsClosedImmersion q := literalSexticOriginalQuotientToPlane_isClosedImmersion K
  have Hleft : IsPullback a g b i :=
    originalCobleConductorNormalizationToStrictTransform_left_cartesian K t hn hp
  have Hambient : IsPullback p b φ π :=
    originalTwoOpen_left_cartesian (originalCobleOldRosterA K) (originalCobleOldRosterB K)
      (originalCobleOldCenterIdeal K) rfl
  have hCart : IsPullback (a ≫ p) g φ (i ≫ π) := Hleft.paste_horiz Hambient
  have hTop : a ≫ p = f ≫ ρ :=
    (originalCobleConductorReesChart_over_affine K t hn hp).trans
      (Spec.map_comp (CommRingCat.ofHom (originalCobleAffinePlaneQuotient K))
        (CommRingCat.ofHom (actualImageFactorRing K)))
  have hBot : i ≫ π = h ≫ q :=
    (originalCobleActualStrictTransformToCurve_over_plane K).symm
  have hOuter : IsPullback (f ≫ ρ) g φ (h ≫ q) :=
    (congrArg₂ (fun z : B ⟶ X => fun w : Γ ⟶ P => IsPullback z g φ w) hTop hBot).mp hCart
  have hRight : IsPullback ρ s φ q := originalCobleAChart_over_originalPlane_cartesian K
  have hc : f ≫ s = g ≫ h := by
    apply (cancel_mono q).mp
    exact (Category.assoc f s q).trans
      ((congrArg (fun a : A ⟶ P => f ≫ a) (originalCobleAChart_over_originalPlane K)).trans
        ((Category.assoc f ρ φ).symm.trans (hOuter.w.trans (Category.assoc g h q).symm)))
  exact hOuter.of_right hc hRight

theorem originalCobleStrictTransform_A_cartesian_exists :
    ∃ g : Spec (CommRingCat.of (SrcA K)) ⟶ OriginalCobleActualStrictTransform K,
      IsPullback (Spec.map (CommRingCat.ofHom (actualImageFactorRing K))) g
        (originalY0SpecInclusion K) (originalCobleActualStrictTransformToCurve K) := by
  obtain ⟨j,hj,hn,hp⟩ := originalCobleOldCoordinateCenter_conductor_generator K
  let F := originalCobleAffineNormalizationFromPlane K
  have hj₀ : j ≠ 0 := fun h => hn ((congrArg F h).trans (map_zero F))
  let t : actualReesIndex (OriginalCobleOldCoordinateCenter K) := ⟨j,hj,hj₀⟩
  exact ⟨originalCobleConductorNormalizationToStrictTransform K t hn hp,
    originalCobleStrictTransform_A_cartesian K t hn hp⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
