import EPIPaperISexticOriginalCobleActualWCanonicalFiniteCellRingRead
import EPIPaperISexticOriginalCobleWPolynomialAmbientHomCoefficient
import EPIPaperISexticOriginalCobleDVRSecondActualWNamedHZeroBound
import EPIActualNativeHomGlobalModelCoefficientUnit
import EPIProductTwistBivariateUnitConstant

/-! Compare the physical native Hom polynomial with the abstract
named O(h,q) global section on the SAME entire original finite
A² cell. Any global native sheaf iso gives a single nonzero BASE
FIELD scalar for ALL sections; thus exact degree-box membership
and injectivity do not need calibrated physical H/V transitions.
Physical pair weights continue to be read in the canonical frame. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativeAmbientHomCoefficientOverlap EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame
open EPI.SchemeNativeCoverFrameCocycle EPI.ProductTwistCoefficientBox EPI.ActualAffineChartGlobalCoordinates
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev W₀ := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev p : Cell.{u} := (⟨1⟩,⟨0⟩)
private abbrev C₀ := C K (v K) (z K) p
private abbrev P₀ (d t : ℕ) := originalCobleWCanonicalActualFramedPolynomialCell K d t p
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K (v K))
private abbrev A (t : ℕ) := (AW K).obj (originalCobleDVRSecondExtendingSource K (v K) t)
private abbrev B (d : ℕ) := (AW K).obj (originalCobleDVRSecondExtendingTarget K (v K) d (d/6))
private abbrev Hom (d t : ℕ) := nativeLinearHomModuleSheaf (A K t) (B K d)
private abbrev M (h : ℤ) (q : ℕ) := originalCobleWNamedBidegreeLine K (v K) (z K) h q

set_option maxRecDepth 1600 in
theorem original_actual_W_canonical_finite_polynomial_constant_times_named
    (d t : ℕ) (h : ℤ) (e : Hom K d t ≅ M K h (d/6)) :
    ∃ c : K, c≠0 ∧ ∀ m : A K t ⟶ B K d,
      originalCobleActualWPolynomialReadback K (v K) d t (P₀ K d t) m =
        Polynomial.C (Polynomial.C c) *
          originalActualWNamedHZeroCellCoordinate K h (d/6) p
            (e.hom.app ⊤ (nativeGlobalLinearHomSectionsEquiv (A K t) (B K d) m)) := by
  let U := C₀ K
  let P := P₀ K d t
  let N := M K h (d/6)
  let n := originalCobleWNamedBidegreeCellFrame K (v K) (z K) h (d/6) 1 0
  let F := originalCobleWNamedBidegreeDegreeSectionFrames K (v K) (z K) h (d/6)
  let g := originalActualWNamedCellRingRead K p
  obtain ⟨u,hu,hCompare⟩ := actual_native_Hom_coefficient_from_global_model_iso
    (A K t) (B K d) N e U P.sourceFrame P.targetFrame n
  obtain ⟨c,hc,hc'⟩ := actual_bivariate_unit_is_base_constant K (g u) (hu.map g.toRingHom)
  refine ⟨c,hc,?_⟩
  intro m
  let s := e.hom.app ⊤ (nativeGlobalLinearHomSectionsEquiv (A K t) (B K d) m)
  let r := originalActualWNamedGlobalCellCoefficient K h (d/6) p s
  have hSelf : (F.on p U le_rfl) = ambientCompatibleFrameSection N U n := by
    let j : U ⟶ U := homOfLE le_rfl
    have hj : j=𝟙 U := Subsingleton.elim _ _
    change N.presheaf.map j.op (F.frame p) = _
    rw [hj,op_id]
    exact (ConcreteCategory.congr_hom (N.presheaf.map_id (op U)) (F.frame p)).trans
      (original_Coble_W_named_degree_section_frame_value K (v K) (z K) h (d/6) p)
  have hr : N.presheaf.map U.leTop.op s=r • ambientCompatibleFrameSection N U n :=
    (original_actual_W_named_local_coefficient_value K h (d/6) p (N.presheaf.map U.leTop.op s)).symm.trans
      (congrArg (r • ·) hSelf)
  let x : Γ(W₀ K,U) := ambientNativeHomFrameCoefficient m U P.sourceFrame P.targetFrame
  have hLocal : x = u*r := hCompare m r hr
  let f := originalCobleActualWPolynomialReadback K (v K) d t P m
  let f' := originalActualWNamedHZeroCellCoordinate K h (d/6) p s
  let y := affineChartGlobalCoordinates P.affine (P.U.topIso.inv x)
  have hP : f = y :=
    original_Coble_actual_W_polynomial_readback_of_ambient_Hom_coefficient K (v K) d t P m
  have hR : y = g x :=
    original_actual_W_canonical_finite_cell_ring_read_equals_named K d t x
  have hMul : g x = g u * g r := (congrArg g hLocal).trans (map_mul g u r)
  have hNamed : g r = f' :=
    (original_actual_W_named_HZero_cell_coordinate_apply K h (d/6) p s).symm
  exact hP.trans (hR.trans (hMul.trans (congrArg₂ (·*·) hc' hNamed)))

theorem original_actual_W_canonical_finite_polynomial_mem_box_of_named
    (d t h : ℕ) (e : Hom K d t ≅ M K h (d/6)) (m : A K t ⟶ B K d) :
    originalCobleActualWPolynomialReadback K (v K) d t (P₀ K d t) m∈coefficientBox K h (d/6) := by
  obtain ⟨c,hc,hCompare⟩ := original_actual_W_canonical_finite_polynomial_constant_times_named K d t h e
  rw [hCompare m]
  exact coefficientBox_mul_actual_bivariate_unit K h (d/6) _
    (Polynomial.C (Polynomial.C c))
    (original_actual_W_named_HZero_mem_coefficient_box K h (d/6)
      (e.hom.app ⊤ (nativeGlobalLinearHomSectionsEquiv (A K t) (B K d) m)))
    (Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
