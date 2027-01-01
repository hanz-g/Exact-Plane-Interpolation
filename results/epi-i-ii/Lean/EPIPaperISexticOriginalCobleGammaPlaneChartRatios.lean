import EPIPaperISexticOriginalCobleNormalizationOriginalProj

/-! The three Cartesian charts of the actual Γ in the old surface,
with exact pullback on powers of old plane coordinate ratios. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalCobleGammaOldPlane :
    OriginalCobleActualStrictTransform K ⟶ Proj (planeGrade K) :=
  originalCobleActualStrictTransformInclusion K ≫ originalCobleGluedOldProjection K

theorem original_Coble_Gamma_old_plane_via_actual_binary_source :
    (originalCobleStrictTransformIsoSource K).hom ≫ literalSexticOriginalToPlane K =
      originalCobleGammaOldPlane K := by
  let e := originalCobleStrictTransformIsoSource K
  let q := literalSexticOriginalQuotientToPlane K
  exact (Category.assoc e.hom (literalSexticOriginalToQuotient K) q).symm.trans
    ((congrArg (fun f => f ≫ q) (originalCobleStrictTransformIsoSource_over_curve K)).trans
      (originalCobleActualStrictTransformToCurve_over_plane K))

abbrev originalCobleGammaActualSourceChart (i : Fin 3) :
    Spec (CommRingCat.of (FormChart K i)) ⟶ OriginalCobleActualStrictTransform K :=
  literalSourceChartInclusion K i ≫ (originalCobleStrictTransformIsoSource K).inv

theorem original_Coble_Gamma_old_plane_true_chart_cartesian (i : Fin 3) :
    IsPullback (literalSexticOriginalPlaneChartMap K i)
      (originalCobleGammaActualSourceChart K i)
      (literalSexticOriginalPlaneInclusion K i) (originalCobleGammaOldPlane K) := by
  let S := Proj (grade K)
  let P := Proj (planeGrade K)
  let ν := literalSexticOriginalToPlane K
  let e := originalCobleStrictTransformIsoSource K
  have hν : ν = e.inv ≫ originalCobleGammaOldPlane K := calc
    ν = (e.inv ≫ e.hom) ≫ ν := (e.inv_hom_id_assoc ν).symm
    _ = e.inv ≫ (e.hom ≫ ν) := Category.assoc _ _ _
    _ = _ := congrArg (fun f => e.inv ≫ f) (original_Coble_Gamma_old_plane_via_actual_binary_source K)
  have h : IsPullback ν e.inv (𝟙 P) (originalCobleGammaOldPlane K) :=
    IsPullback.of_vert_isIso ⟨(Category.comp_id (ν : S ⟶ P)).trans hν⟩
  let k := literalSexticOriginalPlaneInclusion K i
  let t := originalCobleGammaActualSourceChart K i
  let f := originalCobleGammaOldPlane K
  let b := literalSexticOriginalPlaneChartMap K i
  have hp : IsPullback b t (k ≫ 𝟙 P) f :=
    (literalSexticOriginalPlaneChart_isPullback K i).paste_vert h
  exact (congrArg (fun q : Spec (CommRingCat.of (PlaneChart K i)) ⟶ P =>
    IsPullback b t q f) (Category.comp_id k)).mp hp

omit [CharZero K] [IsAlgClosed K] in
theorem original_Coble_Gamma_old_plane_chart_ratio_power (i j : Fin 3) (d : ℕ) :
    literalPullback K i ((literalTargetRatio K i j)^d) = (formRatio K i j)^d :=
  (map_pow (literalPullback K i) (literalTargetRatio K i j) d).trans
    (congrArg (fun x : FormChart K i => x^d) (literalPullback_ratio_exact K i j))

end EPIPaperISexticProj.E0AlgebraicSpecialization
