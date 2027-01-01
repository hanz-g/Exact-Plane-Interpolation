import EPIPaperISexticOriginalCobleDVRSecondWActualProjectiveGlue
import EPIPaperISexticOriginalCobleNormalizationOriginalProj

/-! The actual coefficient map used in the Euler product square equals
the coefficient of the original binary normalization. Neither factor
of the product is silently changed to a different field action. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]

theorem originalCoble_literal_binary_to_plane_over_K :
    literalSexticOriginalToPlane K ≫ Proj.toSpecCoeff (planeGrade K) =
      standardBinaryProjection K := by
  let C := (sexticAffineCover K).openCover
  refine Scheme.Cover.hom_ext C _ _ ?_
  intro i
  change literalSourceChartInclusion K i ≫
    literalSexticOriginalToPlane K ≫ Proj.toSpecCoeff (planeGrade K) =
    literalSourceChartInclusion K i ≫ standardBinaryProjection K
  let a := literalSourceChartInclusion K i
  let b := literalSexticOriginalPlaneInclusion K i
  let r := CommRingCat.ofHom (literalPullback K i)
  let c₀ := CommRingCat.ofHom (algebraMap K (PlaneChart K i))
  let c₁ := CommRingCat.ofHom (algebraMap K (FormChart K i))
  have h₀ : b ≫ Proj.toSpecCoeff (planeGrade K) = Spec.map c₀ :=
    Proj.awayι_toSpecCoeff _ (planeY_grade K i) Nat.zero_lt_one
  have h₁ : a ≫ standardBinaryProjection K = Spec.map c₁ :=
    Proj.awayι_toSpecCoeff _ (forms_grade K i) (by decide : 0 < (6 : ℕ))
  have h₂ : c₀ ≫ r = c₁ := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun x => literalPullback_coeff_exact K i x)
  calc
    _ = (a ≫ literalSexticOriginalToPlane K) ≫ Proj.toSpecCoeff (planeGrade K) :=
      (Category.assoc _ _ _).symm
    _ = (Spec.map r ≫ b) ≫ Proj.toSpecCoeff (planeGrade K) :=
      congrArg (fun z => z ≫ Proj.toSpecCoeff (planeGrade K))
        (literalSexticOriginalToPlane_chart K i)
    _ = Spec.map r ≫ (b ≫ Proj.toSpecCoeff (planeGrade K)) := Category.assoc _ _ _
    _ = Spec.map r ≫ Spec.map c₀ := congrArg (fun z => Spec.map r ≫ z) h₀
    _ = Spec.map (c₀ ≫ r) := (Spec.map_comp c₀ r).symm
    _ = _ := (congrArg Spec.map h₂).trans h₁.symm

variable [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
theorem originalCobleDVRSecondEulerGammaToK_is_original_binary_coefficient :
    originalCobleDVRSecondEulerGammaToK K v =
      (originalCobleStrictTransformIsoSource K).hom ≫ standardBinaryProjection K := by
  let g := originalCobleActualStrictTransformInclusion K
  let h := (originalCobleStrictTransformIsoSource K).hom
  let j := originalCobleDVROldToFirst K v
  let p := originalCobleDVRFirstCoefficientProjection K v
  let p₀ := originalCobleDVROldCoefficientProjection K
  let P₀ := originalCobleGluedOldProjection K
  let k := Proj.toSpecCoeff (planeGrade K)
  let Q := literalSexticOriginalQuotientToPlane K
  let c := CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries K →+* K)
  let C := CommRingCat.ofHom (PowerSeries.C : K →+* PowerSeries K)
  have hj : j ≫ p = p₀ ≫ Spec.map c := (originalCobleDVRFirst_closed_fibre K v).w
  have hC : C ≫ c = 𝟙 _ := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun x => PowerSeries.constantCoeff_C x)
  have hc : Spec.map c ≫ Spec.map C = 𝟙 _ :=
    (Spec.map_comp C c).symm.trans ((congrArg Spec.map hC).trans (Spec.map_id _))
  have h₀ : h ≫ literalSexticOriginalToPlane K = g ≫ P₀ :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ Q) (originalCobleStrictTransformIsoSource_over_curve K)).trans
        (originalCobleActualStrictTransformToCurve_over_plane K))
  have h₁ : h ≫ literalSexticOriginalToPlane K ≫ k = g ≫ p₀ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ k) h₀).trans (Category.assoc _ _ _))
  change (g ≫ j) ≫ p ≫ Spec.map C = _
  calc
    _ = g ≫ (j ≫ p) ≫ Spec.map C := by simp only [Category.assoc]
    _ = g ≫ (p₀ ≫ Spec.map c) ≫ Spec.map C :=
      congrArg (fun z => g ≫ z ≫ Spec.map C) hj
    _ = g ≫ p₀ ≫ (Spec.map c ≫ Spec.map C) := by simp only [Category.assoc]
    _ = g ≫ p₀ := (congrArg (fun z => g ≫ p₀ ≫ z) hc).trans
      (congrArg (fun z => g ≫ z) (Category.comp_id _))
    _ = h ≫ literalSexticOriginalToPlane K ≫ k := h₁.symm
    _ = _ := congrArg (fun z => h ≫ z) (originalCoble_literal_binary_to_plane_over_K K)

end EPIPaperISexticProj.E0AlgebraicSpecialization
