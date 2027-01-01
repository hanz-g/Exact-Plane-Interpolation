import EPIPaperISexticOriginalCobleConductorActualOverlap
import EPIPaperISexticOriginalCobleConductorClosedLeft
import EPIPaperISexticOriginalCobleAChartOverPlane

/-! Compare the actual conductor puncture to the actual original punctured
sextic and its old left Rees leg. Both arrows are formed before comparing
ranges; the comparison is over the same original plane. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace BiranII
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

abbrev OriginalCobleConductorOverlapScheme :=
  literalOriginalADenseOpenScheme K (originalCobleConductorIndexOnCurve K t)
abbrev originalCobleConductorOverlapToQ :=
  literalOriginalADenseOpenToQuotient K (originalCobleConductorIndexOnCurve K t)
abbrev originalCobleConductorOverlapToLeft :
    OriginalCobleConductorOverlapScheme K t ⟶ OriginalCobleOldLeftReesArm K :=
  literalOriginalADenseSourceChart K (originalCobleConductorIndexOnCurve K t) ≫
    originalCobleConductorNormalizationToLeft K t hn hp

theorem originalCobleConductorOverlap_over_plane :
    (originalCobleConductorOverlapToLeft K t hn hp ≫ originalCobleOldLeftEmbedding K) ≫
      originalCobleGluedOldProjection K =
    originalCobleConductorOverlapToQ K t ≫ literalSexticOriginalQuotientToPlane K := by
  let src := literalOriginalADenseSourceChart K (originalCobleConductorIndexOnCurve K t)
  let img := literalOriginalADenseImageChart K (originalCobleConductorIndexOnCurve K t)
  let f := CommRingCat.ofHom (actualImageFactorRing K)
  let ρ := CommRingCat.ofHom (originalCobleAffinePlaneQuotient K)
  let F := CommRingCat.ofHom (originalCobleAffineNormalizationFromPlane K)
  let q := literalSexticOriginalQuotientToPlane K
  let j := originalY0SpecInclusion K
  let φ := parameterization K
  let l := originalCobleConductorNormalizationToLeft K t hn hp
  let b := originalCobleOldLeftEmbedding K
  let p := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)
  let π := originalCobleGluedOldProjection K
  have hLeft : p ≫ φ = b ≫ π :=
    (originalTwoOpen_left_cartesian (originalCobleOldRosterA K) (originalCobleOldRosterB K)
      (originalCobleOldCenterIdeal K) rfl).w
  have hproj : l ≫ p = Spec.map F := originalCobleConductorReesChart_over_affine K t hn hp
  have ha : src ≫ Spec.map f = img := literalOriginalADenseAffine_square K _
  have hc : j ≫ q = Spec.map ρ ≫ φ := originalCobleAChart_over_originalPlane K
  have hF : F = ρ ≫ f := by apply CommRingCat.hom_ext; rfl
  change ((src ≫ l) ≫ b) ≫ π = (img ≫ j) ≫ q
  calc
    ((src ≫ l) ≫ b) ≫ π = (src ≫ l) ≫ (b ≫ π) := Category.assoc _ _ _
    _ = (src ≫ l) ≫ (p ≫ φ) := congrArg (fun g => (src ≫ l) ≫ g) hLeft.symm
    _ = ((src ≫ l) ≫ p) ≫ φ := (Category.assoc _ _ _).symm
    _ = (src ≫ (l ≫ p)) ≫ φ := congrArg (fun g => g ≫ φ) (Category.assoc _ _ _)
    _ = (src ≫ Spec.map F) ≫ φ := congrArg (fun g => (src ≫ g) ≫ φ) hproj
    _ = (src ≫ (Spec.map f ≫ Spec.map ρ)) ≫ φ :=
      congrArg (fun g => (src ≫ g) ≫ φ) ((congrArg Spec.map hF).trans (Spec.map_comp ρ f))
    _ = ((src ≫ Spec.map f) ≫ Spec.map ρ) ≫ φ := congrArg (fun g => g ≫ φ) (Category.assoc _ _ _).symm
    _ = (img ≫ Spec.map ρ) ≫ φ := congrArg (fun g => (g ≫ Spec.map ρ) ≫ φ) ha
    _ = img ≫ (Spec.map ρ ≫ φ) := Category.assoc _ _ _
    _ = img ≫ (j ≫ q) := congrArg (fun g => img ≫ g) hc.symm
    _ = (img ≫ j) ≫ q := (Category.assoc _ _ _).symm

private theorem conductorOverlap_rangeInOldPuncture :
    Set.range (originalCobleConductorOverlapToLeft K t hn hp ≫ originalCobleOldLeftEmbedding K) ⊆
      Set.range (originalCobleOldPuncturedLeg K) := by
  let l := originalCobleConductorOverlapToLeft K t hn hp ≫ originalCobleOldLeftEmbedding K
  let U := originalCobleOldPuncturedOpen K
  let π := originalCobleGluedOldProjection K
  let v := originalCobleConductorOverlapToQ K t
  let q := literalSexticOriginalQuotientToPlane K
  let _ : IsOpenImmersion v := originalCobleConductorLocalizedToQ_isOpenImmersion K t
  rintro _ ⟨x,rfl⟩
  have hx : v x ∈ v.opensRange := Scheme.Hom.mem_opensRange.mpr ⟨x,rfl⟩
  have hv : v.opensRange ≤ originalCobleCurvePuncturedOpen K :=
    (originalCobleConductorLocalizedToQ_range K t hp).trans_le inf_le_right
  have hq : q (v x) ∈ originalCobleMarkedPlaneComplement K :=
    (Scheme.Hom.mem_preimage q).mp (hv hx)
  have hα : π (l x) = q (v x) :=
    (Scheme.Hom.comp_apply l π x).symm.trans
      ((congrArg (fun g : OriginalCobleConductorOverlapScheme K t ⟶ originalPlane K => g x)
        (originalCobleConductorOverlap_over_plane K t hn hp)).trans (Scheme.Hom.comp_apply v q x))
  change l x ∈ Set.range U.ι
  rw [U.range_ι]
  exact (Scheme.Hom.mem_preimage π).mpr (hα.symm ▸ hq)

def originalCobleConductorOverlapToOldPuncture :
    OriginalCobleConductorOverlapScheme K t ⟶ (originalCobleOldPuncturedOpen K).toScheme :=
  IsOpenImmersion.lift (originalCobleOldPuncturedLeg K)
    (originalCobleConductorOverlapToLeft K t hn hp ≫ originalCobleOldLeftEmbedding K)
    (conductorOverlap_rangeInOldPuncture K t hn hp)

theorem originalCobleConductorOverlapToOldPuncture_fac :
    originalCobleConductorOverlapToOldPuncture K t hn hp ≫ originalCobleOldPuncturedLeg K =
      originalCobleConductorOverlapToLeft K t hn hp ≫ originalCobleOldLeftEmbedding K :=
  IsOpenImmersion.lift_fac _ _ (conductorOverlap_rangeInOldPuncture K t hn hp)

def originalCobleConductorOverlapToPuncturedSextic :
    OriginalCobleConductorOverlapScheme K t ⟶ OriginalCoblePuncturedSextic K :=
  pullback.lift (originalCobleConductorOverlapToOldPuncture K t hn hp)
    (originalCobleConductorOverlapToQ K t) <| by
      let j := originalCobleOldPuncturedLeg K
      let π := originalCobleGluedOldProjection K
      let r := originalCobleConductorOverlapToOldPuncture K t hn hp
      exact (Category.assoc r j π).symm.trans
        ((congrArg (fun g => g ≫ π) (originalCobleConductorOverlapToOldPuncture_fac K t hn hp)).trans
          (originalCobleConductorOverlap_over_plane K t hn hp))

theorem originalCobleConductorOverlapToPuncturedSextic_over_curve :
    originalCobleConductorOverlapToPuncturedSextic K t hn hp ≫ originalCoblePuncturedSexticToCurve K =
      originalCobleConductorOverlapToQ K t :=
  pullback.lift_snd _ _ _

theorem originalCobleConductorOverlapToPuncturedSextic_over_left :
    originalCobleConductorOverlapToPuncturedSextic K t hn hp ≫ originalCoblePuncturedSexticToOld K =
      originalCobleConductorOverlapToLeft K t hn hp ≫ originalCobleOldLeftEmbedding K := by
  let c := originalCobleConductorOverlapToPuncturedSextic K t hn hp
  let s := originalCoblePuncturedSexticInclusion K
  let j := originalCobleOldPuncturedLeg K
  have h : c ≫ s = originalCobleConductorOverlapToOldPuncture K t hn hp :=
    pullback.lift_fst _ _ _
  exact (Category.assoc c s j).symm.trans
    ((congrArg (fun g => g ≫ j) h).trans (originalCobleConductorOverlapToOldPuncture_fac K t hn hp))

end EPIPaperISexticProj.E0AlgebraicSpecialization
