import EPIPaperISexticOriginalCobleConductorLeftDiagram

/-! The genuine left-arm schematic closure is the kernel of the
closed normalization chart lift. The equality is of entire ideal sheaves
on the exact old left Rees arm, not only on one chosen affine Rees chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace BiranII
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable (t : actualReesIndex (OriginalCobleOldCoordinateCenter K))
variable (hn : originalCobleAffineNormalizationFromPlane K t.val ≠ 0)
variable (hp : (OriginalCobleOldCoordinateCenter K).map (originalCobleAffineNormalizationFromPlane K) =
  Ideal.span {originalCobleAffineNormalizationFromPlane K t.val})

private theorem conductorLeftSquareToPunctured_isOpenImmersion :
    IsOpenImmersion (originalCobleConductorOverlapToPuncturedSextic K t hn hp) := by
  let w := originalCobleConductorOverlapToPuncturedSextic K t hn hp
  let k := originalCoblePuncturedSexticToCurve K
  let _ : IsOpenImmersion k := originalCoblePuncturedSexticToCurve_isOpenImmersion K
  let _ : IsOpenImmersion (w ≫ k) :=
    (congrArg (fun a => IsOpenImmersion a)
      (originalCobleConductorOverlapToPuncturedSextic_over_curve K t hn hp)).mpr
        (originalCobleConductorLocalizedToQ_isOpenImmersion K t)
  exact IsOpenImmersion.of_comp w k

theorem originalCobleConductorPuncturedLeft_cartesian :
    IsPullback (originalCobleConductorOverlapToLeft K t hn hp)
      (originalCobleConductorOverlapToPuncturedSextic K t hn hp)
      (originalCobleOldLeftEmbedding K) (originalCoblePuncturedSexticToOld K) := by
  let w := originalCobleConductorOverlapToPuncturedSextic K t hn hp
  let k := originalCoblePuncturedSexticToCurve K
  let b := originalCobleOldLeftEmbedding K
  let d := originalCoblePuncturedSexticToOld K
  let l := originalCobleConductorOverlapToLeft K t hn hp
  let q := literalSexticOriginalQuotientToPlane K
  let π := originalCobleGluedOldProjection K
  let X := originalOpen K
  let Q := LiteralSexticQuotientProj K
  let U := literalSexticQuotientY0Open K
  let V := originalCobleCurvePuncturedOpen K
  let g := originalCobleConductorOverlapToQ K t
  let _ : IsOpenImmersion w := conductorLeftSquareToPunctured_isOpenImmersion K t hn hp
  let _ : IsOpenImmersion k := originalCoblePuncturedSexticToCurve_isOpenImmersion K
  let _ : IsOpenImmersion g := originalCobleConductorLocalizedToQ_isOpenImmersion K t
  let _ : IsOpenImmersion b := originalCobleOldLeftEmbedding_isOpenImmersion K
  have hk : k.opensRange = V := originalCoblePuncturedSexticToCurve_opensRange K
  have hπ : d ≫ π = k ≫ q :=
    (Category.assoc (originalCoblePuncturedSexticInclusion K) (originalCobleOldPuncturedLeg K) π).trans
      pullback.condition
  have hD : d ⁻¹ᵁ b.opensRange = k ⁻¹ᵁ U := by
    calc
      _ = d ⁻¹ᵁ (π ⁻¹ᵁ X) := congrArg (fun A => d ⁻¹ᵁ A) (originalCobleOldLeftEmbedding_range K)
      _ = (d ≫ π) ⁻¹ᵁ X := (Scheme.Hom.comp_preimage d π X).symm
      _ = (k ≫ q) ⁻¹ᵁ X := congrArg (fun F => F ⁻¹ᵁ X) hπ
      _ = k ⁻¹ᵁ (q ⁻¹ᵁ X) := Scheme.Hom.comp_preimage k q X
      _ = k ⁻¹ᵁ U := congrArg (fun A => k ⁻¹ᵁ A) (literalSexticQuotientY0_preimage K)
  have hpreV : k ⁻¹ᵁ V = ⊤ :=
    (congrArg (fun A => k ⁻¹ᵁ A) hk.symm).trans (Scheme.Hom.preimage_opensRange k)
  have hrange : (w ≫ k).opensRange = g.opensRange := by
    apply Opens.ext
    change Set.range (w ≫ k) = Set.range g
    exact congrArg (fun a : OriginalCobleConductorOverlapScheme K t ⟶ Q => Set.range a)
      (originalCobleConductorOverlapToPuncturedSextic_over_curve K t hn hp)
  have hcomp : k ''ᵁ w.opensRange = g.opensRange :=
    (Scheme.Hom.opensRange_comp w k).symm.trans hrange
  have hW : w.opensRange = k ⁻¹ᵁ U := by
    calc
      _ = k ⁻¹ᵁ (k ''ᵁ w.opensRange) := (k.preimage_image_eq w.opensRange).symm
      _ = k ⁻¹ᵁ g.opensRange := congrArg (fun A : Q.Opens => k ⁻¹ᵁ A) hcomp
      _ = k ⁻¹ᵁ (U ⊓ V) := congrArg (fun A : Q.Opens => k ⁻¹ᵁ A)
        (originalCobleConductorLocalizedToQ_range K t hp)
      _ = (k ⁻¹ᵁ U) ⊓ (k ⁻¹ᵁ V) := k.preimage_inf
      _ = k ⁻¹ᵁ U := by rw [hpreV,inf_top_eq]
  exact IsOpenImmersion.isPullback l w b d
    (originalCobleConductorOverlapToPuncturedSextic_over_left K t hn hp) (hD.trans hW.symm)

theorem originalCobleConductorLeft_kernel_eq_strict_restriction :
    (originalCobleStrictTransformIdeal K).comap (originalCobleOldLeftEmbedding K) =
      (originalCobleConductorNormalizationToLeft K t hn hp).ker := by
  let d := originalCoblePuncturedSexticToOld K
  let b := originalCobleOldLeftEmbedding K
  let w := originalCobleConductorOverlapToPuncturedSextic K t hn hp
  let l := originalCobleConductorOverlapToLeft K t hn hp
  let n := originalCobleConductorNormalizationToLeft K t hn hp
  let s := literalOriginalADenseSourceChart K (originalCobleConductorIndexOnCurve K t)
  let _ : IsOpenImmersion b := originalCobleOldLeftEmbedding_isOpenImmersion K
  let _ : QuasiCompact d := originalCoblePuncturedSexticToOld_quasiCompact K
  have h' : d.ker.comap b = l.ker := by
    apply Scheme.IdealSheafData.ext
    funext A
    exact (Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion d.ker b A).trans
      (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion d l w b
        (originalCobleConductorPuncturedLeft_cartesian K t hn hp) A).symm
  have hs : s.ker = ⊥ := originalCobleConductorLocalizedToSource_kernel K t hn
  have hk : l.ker = n.ker :=
    (Scheme.Hom.ker_comp s n).trans
      ((congrArg (fun I => I.map n) hs).trans (Scheme.IdealSheafData.map_bot n))
  exact h'.trans hk

end EPIPaperISexticProj.E0AlgebraicSpecialization
