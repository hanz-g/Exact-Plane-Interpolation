import EPIPaperISexticOriginalCobleStrictTransformExceptionalFibreIntersection
import EPIPaperISexticOriginalCobleDVRWholeOldFibre

/-! The actual old Coble plane K-valued mark is over its original
coefficient field, not merely a point of the same underlying space.
The actual exceptional fibre's old projection has its original marked
Spec K leg as coefficient. No new mark, scalar descent or section. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIPaperI.ActualPlaneChartZero.NativeScheme (parameterization)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

/-- The exact original A-chart's old plane coefficient reads the
original affine image ring's scalar inclusion. -/
theorem original_Coble_AChart_plane_coefficient_read :
    originalY0SpecInclusion K ≫ literalSexticOriginalQuotientToPlane K ≫
      Proj.toSpecCoeff (planeGrade K) =
      Spec.map (CommRingCat.ofHom (algebraMap K (AffineImageRing K))) := by
  let q := CommRingCat.ofHom (originalCobleAffinePlaneQuotient K)
  let a := CommRingCat.ofHom (MvPolynomial.C : K →+* Poly₂ K)
  let c := Proj.toSpecCoeff (planeGrade K)
  have hφ : parameterization K ≫ c = Spec.map a :=
    EPIPaperI.OriginalX0MarkedPointNativeReadback.originalParameterization_overCoefficients
  have hq : a≫q = CommRingCat.ofHom (algebraMap K (AffineImageRing K)) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun _ => rfl)
  calc
    _ = (originalY0SpecInclusion K ≫ literalSexticOriginalQuotientToPlane K) ≫ c :=
      (Category.assoc _ _ _).symm
    _ = (Spec.map q ≫ parameterization K) ≫ c :=
      congrArg (fun z => z≫c) (originalCobleAChart_over_originalPlane K)
    _ = Spec.map q ≫ (parameterization K ≫ c) := Category.assoc _ _ _
    _ = Spec.map q ≫ Spec.map a := congrArg (Spec.map q ≫ ·) hφ
    _ = Spec.map (a≫q) := (Spec.map_comp a q).symm
    _ = _ := congrArg Spec.map hq

variable [CharZero K] [IsAlgClosed K]

/-- All ten actual original field arrows use the same structure K,
on the very original old projective plane. -/
theorem original_Coble_marked_plane_field_point_over_K (i : ActualE0PairIndex) :
    originalCobleGluedOldMarkedPlaneFieldPoint K i ≫ Proj.toSpecCoeff (planeGrade K) =
      𝟙 (Spec (CommRingCat.of K)) := by
  let m := Spec.map (CommRingCat.ofHom (originalY0MarkedAffineRead K i))
  let b := originalY0SpecInclusion K
  let f := literalSexticOriginalQuotientToPlane K
  let c := Proj.toSpecCoeff (planeGrade K)
  let q := originalY0CoefficientStructure K
  have h : b≫f≫c=b≫q :=
    (original_Coble_AChart_plane_coefficient_read K).trans
      (originalY0SpecInclusion_overCoeff K).symm
  change ((m≫b)≫f)≫c = _
  calc
    _ = m≫b≫f≫c := by simp only [Category.assoc]
    _ = m≫b≫q := congrArg (m≫·) h
    _ = (m≫b)≫q := (Category.assoc _ _ _).symm
    _ = _ := originalY0MarkedFieldPoint_section K i

/-- The true old exceptional fibre uses its actual marked field
projection, compatibly with the whole old family's coefficient arrow. -/
theorem original_Coble_old_exceptional_field_projection_over_K (i : ActualE0PairIndex) :
    pullback.fst (originalCobleGluedOldProjection K) (originalCobleGluedOldMarkedPlaneFieldPoint K i) ≫
      originalCobleDVROldCoefficientProjection K =
    pullback.snd (originalCobleGluedOldProjection K) (originalCobleGluedOldMarkedPlaneFieldPoint K i) := by
  let π := originalCobleGluedOldProjection K
  let m := originalCobleGluedOldMarkedPlaneFieldPoint K i
  let c := Proj.toSpecCoeff (planeGrade K)
  change pullback.fst π m ≫ (π≫c) = pullback.snd π m
  calc
    _ = (pullback.fst π m≫π)≫c := (Category.assoc _ _ _).symm
    _ = (pullback.snd π m≫m)≫c := congrArg (fun z => z≫c) pullback.condition
    _ = pullback.snd π m≫(m≫c) := Category.assoc _ _ _
    _ = pullback.snd π m≫𝟙 _ :=
      congrArg (pullback.snd π m≫·) (original_Coble_marked_plane_field_point_over_K K i)
    _ = _ := Category.comp_id _

end EPIPaperISexticProj.E0AlgebraicSpecialization
