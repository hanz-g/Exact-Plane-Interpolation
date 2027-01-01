import EPIPaperISexticOriginalCobleOriginalGammaAOldReesOpenRatio

/-! Real old-chart comparison on the original canonical normalized Γ_A.
It gives the same original affine plane coordinate on every actual overlap,
not a new homomorphism picked by abstract graph data. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalCobleOldLeftEmbedding_isOpenImmersion
attribute [local instance] actual_old_Rees_glued_chart_isOpenImmersion
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev J := OriginalCobleOldCoordinateCenter K
private abbrev Q := Spec (CommRingCat.of (SrcA K))
private abbrev F := originalCobleAffineNormalizationFromPlane K
private abbrev A (t : actualReesIndex (J K)) := originalCobleOldReesAffineToGlued K t
private abbrev L (t : actualReesIndex (J K)) := originalCobleOldReesAffineToLeft K t
private abbrev U := originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformInclusion K
private abbrev π := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)
private abbrev B (t : actualReesIndex (J K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Poly₂ K) (actualReesChart (J K) t)))

theorem originalCobleActualGammaA_oldChartPlane_readback
    (s t : actualReesIndex (J K)) (hn : F K s.val ≠ 0)
    (hp : (J K).map (F K) = Ideal.span (Set.singleton (F K s.val))) :
    let V : (Q K).Opens := U K ⁻¹ᵁ (A K t).opensRange
    ∃ χ : V.toScheme ⟶ Spec (CommRingCat.of (actualReesChart (J K) t)),
      χ ≫ A K t = V.ι ≫ U K ∧
      χ ≫ B K t = V.ι ≫ Spec.map (CommRingCat.ofHom (F K)) := by
  let f := Spec.map (CommRingCat.ofHom (originalCobleConductorReesChartRingHom K s hn hp))
  let b := originalCobleOldLeftEmbedding K
  let V : (Q K).Opens := U K ⁻¹ᵁ (A K t).opensRange
  have hIn : Set.range (V.ι ≫ U K) ⊆ Set.range (A K t) := by
    rintro _ ⟨x,rfl⟩
    have hx : U K (V.ι x) ∈ (A K t).opensRange :=
      (Scheme.Hom.mem_preimage (U K)).mp x.property
    exact Scheme.Hom.mem_opensRange.mp hx
  let χ := IsOpenImmersion.lift (A K t) (V.ι ≫ U K) hIn
  have hχ : χ ≫ A K t = V.ι ≫ U K := IsOpenImmersion.lift_fac _ _ _
  have hG : f ≫ A K s = U K := (originalCobleActualGammaCanonicalA_native_carte K s hn hp).w
  have hLeft : χ ≫ L K t = V.ι ≫ (f ≫ L K s) := by
    apply (cancel_mono b).mp
    calc
      _ = χ ≫ A K t := Category.assoc _ _ _
      _ = V.ι ≫ U K := hχ
      _ = V.ι ≫ (f ≫ A K s) := congrArg (fun z => V.ι ≫ z) hG.symm
      _ = _ := by
        change V.ι ≫ (f ≫ (L K s ≫ b)) = (V.ι ≫ (f ≫ L K s)) ≫ b
        exact (congrArg (fun z => V.ι ≫ z) (Category.assoc f (L K s) b).symm).trans
          (Category.assoc V.ι (f ≫ L K s) b).symm
  have hT : L K t ≫ π K = B K t := reesActualChart_awayι_projToBaseSpec (J K) t
  have hS : (f ≫ L K s) ≫ π K = Spec.map (CommRingCat.ofHom (F K)) :=
    originalCobleConductorReesChart_over_affine K s hn hp
  refine ⟨χ,hχ,?_⟩
  calc
    _ = χ ≫ (L K t ≫ π K) := congrArg (fun z => χ ≫ z) hT.symm
    _ = (χ ≫ L K t) ≫ π K := (Category.assoc _ _ _).symm
    _ = (V.ι ≫ (f ≫ L K s)) ≫ π K := congrArg (fun z => z ≫ π K) hLeft
    _ = V.ι ≫ ((f ≫ L K s) ≫ π K) := Category.assoc _ _ _
    _ = _ := congrArg (fun z => V.ι ≫ z) hS

end EPIPaperISexticProj.E0AlgebraicSpecialization
