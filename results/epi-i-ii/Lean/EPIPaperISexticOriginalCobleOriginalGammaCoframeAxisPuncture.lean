import EPIPaperISexticOriginalCobleOriginalGammaCoframeAxisCover
import EPIPaperISexticOriginalCobleOldLeftMarkDispatch

/-! The axis parts of both true binary affine charts can be chosen on the
actual punctured old surface. Thus the old exceptional ideal is a unit
there and the original total and strict sextic ideals agree there. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev G := OriginalCobleActualStrictTransform K
private abbrev h := (originalCobleStrictTransformIsoSource K).hom
private abbrev j := originalCobleActualStrictTransformInclusion K
private abbrev D (f : Poly K) : (G K).Opens := (h K) ⁻¹ᵁ Proj.basicOpen (grade K) f

theorem originalCobleGammaOldLeft_preimage_actual_A :
    (j K) ⁻¹ᵁ originalCobleOldLeftImage K = D K (formA K) := by
  let π := originalCobleGluedOldProjection K
  let F := literalSexticOriginalToPlane K
  let p := literalSexticOriginalToQuotient K
  let q := literalSexticOriginalQuotientToPlane K
  let g := originalCobleActualStrictTransformToCurve K
  let U := originalOpen K
  have hproj : (h K) ≫ F = (j K) ≫ π :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun v => v ≫ q) (originalCobleStrictTransformIsoSource_over_curve K)).trans
        (originalCobleActualStrictTransformToCurve_over_plane K))
  have hpre : F ⁻¹ᵁ U = Proj.basicOpen (grade K) (formA K) :=
    literalSexticOriginalToPlane_full_preimage K 0
  change (j K) ⁻¹ᵁ (π ⁻¹ᵁ U) = _
  exact (Scheme.Hom.comp_preimage (j K) π U).symm.trans
    ((congrArg (fun v => v ⁻¹ᵁ U) hproj.symm).trans
      ((Scheme.Hom.comp_preimage (h K) F U).trans
        (congrArg (fun V => (h K) ⁻¹ᵁ V) hpre)))

theorem originalCobleGammaOutsideA_lies_old_puncture (x : G K)
    (hx : x ∉ D K (formA K)) :
    j K x ∈ originalCobleOldDensePuncture K := by
  classical
  let a := originalCobleOldLeftEmbedding K
  let _ : IsOpenImmersion a := originalCobleOldLeftEmbedding_isOpenImmersion K
  by_contra hn
  obtain ⟨y,_,hy,_⟩ := originalCobleOld_offPuncture_left_over_mark K (j K x) hn
  have hL : j K x ∈ a.opensRange := Scheme.Hom.mem_opensRange.mpr ⟨y,hy⟩
  have hz : x ∈ (j K) ⁻¹ᵁ originalCobleOldLeftImage K :=
    (Scheme.Hom.mem_preimage (j K)).mpr
      ((congrArg (fun V => j K x ∈ V) (originalCobleOldLeftEmbedding_range K)).mp hL)
  exact hx ((congrArg (fun V => x ∈ V) (originalCobleGammaOldLeft_preimage_actual_A K)).mp hz)

private theorem originalCobleGammaAxisCover_refine_old_puncture (q v : Poly K)
    (hs : D K q ≤ D K (formA K) ⊔ D K v) :
    D K q ≤ D K (formA K) ⊔ (D K v ⊓ ((j K) ⁻¹ᵁ originalCobleOldDensePuncture K)) := by
  classical
  intro x hx
  rcases hs hx with hA | hv
  · exact Or.inl hA
  · by_cases hA : x ∈ D K (formA K)
    · exact Or.inl hA
    · exact Or.inr ⟨hv,(Scheme.Hom.mem_preimage (j K)).mpr
        (originalCobleGammaOutsideA_lies_old_puncture K x hA)⟩

theorem originalCobleGammaAxisCover_finite_actual_punctured_plane_chart :
    D K (coordZ K) ≤ D K (formA K) ⊔
      (D K (formC K * originalCobleGammaBranchPolynomialHomogeneous K) ⊓
        ((j K) ⁻¹ᵁ originalCobleOldDensePuncture K)) := by
  let P := originalCobleGammaBranchPolynomialHomogeneous K
  apply originalCobleGammaAxisCover_refine_old_puncture
  have hcover : D K (coordZ K) ≤ (h K) ⁻¹ᵁ (Proj.basicOpen (grade K) (formA K) ⊔
      (Proj.basicOpen (grade K) (formC K) ⊓ Proj.basicOpen (grade K) P)) :=
    (h K).preimage_mono (originalCobleGammaBinaryCover_finite_axis K)
  have hh : Proj.basicOpen (grade K) (formC K) ⊓ Proj.basicOpen (grade K) P =
      Proj.basicOpen (grade K) (formC K * P) := (Proj.basicOpen_mul _ _ _).symm
  exact hcover.trans (le_of_eq ((h K).preimage_sup.trans
    (congrArg (fun W => D K (formA K) ⊔ (h K) ⁻¹ᵁ W) hh)))

theorem originalCobleGammaAxisCover_infinite_actual_punctured_plane_chart :
    D K (coordX K) ≤ D K (formA K) ⊔
      (D K (formB K * originalCobleGammaBranchPolynomialHomogeneous K) ⊓
        ((j K) ⁻¹ᵁ originalCobleOldDensePuncture K)) := by
  let P := originalCobleGammaBranchPolynomialHomogeneous K
  apply originalCobleGammaAxisCover_refine_old_puncture
  have hcover : D K (coordX K) ≤ (h K) ⁻¹ᵁ (Proj.basicOpen (grade K) (formA K) ⊔
      (Proj.basicOpen (grade K) (formB K) ⊓ Proj.basicOpen (grade K) P)) :=
    (h K).preimage_mono (originalCobleGammaBinaryCover_infinite_axis K)
  have hh : Proj.basicOpen (grade K) (formB K) ⊓ Proj.basicOpen (grade K) P =
      Proj.basicOpen (grade K) (formB K * P) := (Proj.basicOpen_mul _ _ _).symm
  exact hcover.trans (le_of_eq ((h K).preimage_sup.trans
    (congrArg (fun W => D K (formA K) ⊔ (h K) ⁻¹ᵁ W) hh)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
