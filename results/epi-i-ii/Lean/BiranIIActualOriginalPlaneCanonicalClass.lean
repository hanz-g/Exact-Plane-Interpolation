import BiranIIActualOriginalPlaneTotalTransformBase
import EPIPaperIEulerTwoLines
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Adjunction

/-! The actual native canonical bundle of the literal original Fin3
plane is O(-3). Its native Picard generator and square-one class are
the exact original ones. Adjunction is applied to the actual coordinate
Cartier line from that same Picard theorem, using its calibrated
projective-line model over the very same field. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open BiranII.OriginalPlaneActualPicardGenerator
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open EPI.Incidence.Coble
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_plane_canonical_class (k : Type u) [Field k] :
    let P := originalPlane k
    let π : P ⟶ Spec (.of k) := Proj.toSpecCoeff (grade k)
    let _ : P.Over (Spec (.of k)) := ⟨π⟩
    let _ : SmoothOfRelativeDimension 2 (P ↘ Spec (.of k)) :=
      EPI.Incidence.Coble.ProperBridge.smooth_space k 2
    mk (P.canonicalBundle k 2) = originalPlaneHyperplaneClass k ^ (-3 : ℤ) := by
  classical
  intro P π ov sm
  let _ : P.Over (Spec (.of k)) := ov
  let _ : SmoothOfRelativeDimension 2 (P ↘ Spec (.of k)) := sm
  let _ : SmoothOfRelativeDimension 2 π := EPI.Incidence.Coble.ProperBridge.smooth_space k 2
  let _ : Smooth (P ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 _
  let _ : Smooth π := SmoothOfRelativeDimension.smooth 2 _
  obtain ⟨hInt,hProper,_hSmooth,hProj,hGen,hSelf,_hTwo⟩ :=
    actual_original_plane_total_transform_base k
  let _ : IsIntegral P := hInt
  let _ : IsProper π := hProper
  let _ : P.IsProjectiveOver k := hProj
  let _ : ∀ x : P, UniqueFactorizationMonoid (P.presheaf.stalk x) := fun x => by
    let _ := isRegularLocalRing_stalk_of_smooth π x
    infer_instance
  have hDim : topologicalKrullDim P ≤ 2 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension π (n := 2)).le
  let I : P.IdealSheafData := FiberEquation.line k
  let H := originalPlaneHyperplaneClass k
  obtain ⟨hCart,_hIntLine,hClass,_hGen'⟩ := actual_original_plane_picard_generator k
  change (mk hCart.toInvertibleSheaf)⁻¹ = H at hClass
  let q : ProjCoordinates.space k 1 ≅ I.subscheme := StrictLine.model k
  let e : I.subscheme ≅ projectiveLine k := q.symm ≪≫ CurveEuler.standard k
  have hGround : q.hom ≫ (I.subschemeι ≫ π) = ProjCoordinates.ground k 1 := by
    simpa only [StrictLine.coordinate,Category.assoc] using StrictLine.coordinate_ground k
  have hE : e.hom ≫ (projectiveLine k ↘ Spec (.of k)) = I.subschemeι ≫ π := by
    change (q.inv ≫ (CurveEuler.standard k).hom) ≫
      (projectiveLine k ↘ Spec (.of k)) = _
    rw [Category.assoc,CurveEuler.standard_ground,← hGround,Iso.inv_hom_id_assoc]
  let _ : e.hom.IsOver (Spec (.of k)) := ⟨hE⟩
  let _ : SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of k)) :=
    e.smoothOfRelativeDimension_one_of_projectiveLine
  let _ : GeometricallyConnected (I.subscheme ↘ Spec (.of k)) :=
    e.geometricallyConnected_of_projectiveLine
  let _ : I.subscheme.IsProjectiveOver k := Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  let _ : Module.Finite k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProjectiveOver k (InvertibleSheaf.trivial I.subscheme).obj 1
  have hGenus : I.subscheme.genus k = 0 :=
    (genus_eq_of_isIso (k := k) e.hom).trans (projectiveLine.genus_eq_zero k)
  let K := mk (P.canonicalBundle k 2)
  let ω := FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.relativeDifferentials k P)
  have hω : K = mk ω := by
    apply mk_eq_mk_iff.mpr
    exact ⟨differentialFormsIsoDet k P 2⟩
  have hAdj := hCart.two_mul_genus_sub_two_eq_classIntersectionNumber (k := k)
  change 2*(I.subscheme.genus k:ℤ)-2 =
    classIntersectionNumber k P (mk hCart.toInvertibleSheaf)⁻¹ (mk hCart.toInvertibleSheaf)⁻¹ +
      classIntersectionNumber k P (mk hCart.toInvertibleSheaf)⁻¹ (mk ω) at hAdj
  rw [hClass,hSelf,hGenus] at hAdj
  have hHK : classIntersectionNumber k P H K = -3 := by
    rw [hω]
    omega
  obtain ⟨d,hD⟩ := hGen K
  change K = H^d at hD
  rw [hD,classIntersectionNumber_zpow_right k hDim,hSelf,mul_one] at hHK
  have hd : d = -3 := hHK
  change K = H ^ (-3 : ℤ)
  rw [hD,hd]

end
end BiranII.JointOrdinary
