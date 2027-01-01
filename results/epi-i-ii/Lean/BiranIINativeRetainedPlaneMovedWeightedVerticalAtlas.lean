import BiranIINativeRetainedPlaneFirstStrictWeightedTransport
import BiranIIOriginalFirstWeightedVerticalGlobalAtlas

/-! Exact specialization of the existing complete original marked/off
weighted vertical atlas to the same moved canonical rostering. This
isolates the actual JV regular-principal proof from the large
existential theorem containing the native line and global sections. -/
namespace BiranII.NativeRetainedPlaneMovedWeightedVerticalAtlas
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPI.ActualPolynomialPlaneRationalMarks
open BiranII.NativeRetainedPlaneExtension BiranII.NativeRetainedPlaneMarkedAction
open BiranII.NativeRetainedPlaneFirstReesCharts BiranII.NativeRetainedPlaneFirstReesReindex
open BiranII.NativeRetainedPlaneFirstAllTagChartIso BiranII.NativeRetainedPlaneFirstGluedIso
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalAbsoluteFirstCenterCover
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterRelativeIndex BiranII.OriginalFirstCenterRelativeSourceDiagram
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalPointedCoordinateGraph BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstPrebaseStrictOpenProductReadback BiranII.OriginalZeroCutOpenKernelIso
open BiranII.NativeRetainedPlaneFirstStrictKernelTransport BiranII.NativeRetainedPlaneWeightedZeroRosterTransport
open BiranII.OriginalFirstWeightedVerticalGlobalAtlas
open EPI.ActualNativeRegularIdealPullback
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w
variable (k : Type u) [Field k] [Infinite k]
local notation "ProjF" F:arg => (Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F))
local notation "projF" F:arg =>
  (Proj.toSpecCoeff (R := F) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F))
local notation "ProdF" F:arg => (pullback (projF F) (originalParameterProjection F))
variable {ι : Type w} (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (g : (k × k) ≃ₗ[k] (k × k)) [Finite ι] (p : ι → k × k)

local notation "vMoved" => (actualPlaneFirstMovedAffineChart k A v g)
local instance movedChartOpen : ∀ i : ι, IsOpenImmersion (vMoved i) :=
  actual_plane_first_moved_affine_chart_open k A v g
local notation "hvMoved" => (actual_plane_first_moved_affine_chart_ground k A v hv g)
local notation "mOld" => (fun i : ι => actualPolynomialPlaneMark k (p i))
local notation "mNew" => (fun i : ι => actualPolynomialPlaneMark k (g (p i)))
local notation "hbaseNew" => (fun i : ι => actual_polynomial_plane_mark_over_ground k (g (p i)))
local notation "INew" => (actualPlaneZeroCenter k (fun i => g (p i)))
local notation "hINew" => (BiranII.NativeRetainedPlaneFirstGluedIso.actual_plane_zero_center_eq_raw k (fun i => g (p i)))
local notation "avoidNew" av:arg => (actual_plane_moved_avoid k A v g p av)
local notation "ownsNew" ow:arg => (actual_plane_moved_owns k A v g p ow)


local notation "ZNew" av:arg ow:arg => (originalFirstGluedRees (π := projF k) (A := A) (v := vMoved) (hv := hvMoved) (I := INew)
    (p := mNew) (hbase := hbaseNew) (hI := hINew) (avoid := avoidNew av) (owns := ownsNew ow))
local notation "qNew" av:arg ow:arg => (originalFirstGluedToProduct (π := projF k) (A := A) (v := vMoved) (hv := hvMoved) (I := INew)
    (p := mNew) (hbase := hbaseNew) (hI := hINew) (avoid := avoidNew av) (owns := ownsNew ow))


theorem actual_plane_first_moved_weighted_vertical_atlas
    (avoid : ∀ i l : ι, l ≠ i → Disjoint (Set.range (v i)) (Set.range (mOld l)))
    (owns : ∀ i : ι, Set.range (mOld i) ⊆ Set.range (v i))
    (sV : Finset ι) (weightV : ι → ℕ) :
    let Z1 : Scheme.{u} := ZNew avoid owns
    let Q1 : Z1 ⟶ ProdF k := qNew avoid owns
    let JV1 : Z1.IdealSheafData := ∏ i ∈ sV,
      (((originalSurfaceZeroRosterMark (π := projF k) (p := mNew) (hbase := hbaseNew) i).ker).comap Q1)^weightV i
    RegularPrincipalAroundEveryPoint JV1 := by
  intro Z1 Q1 JV1
  exact actual_original_first_weighted_vertical_global_atlas
    (π := projF k) (A := A) (v := vMoved) (hv := hvMoved) (I := INew)
    (p := mNew) (hbase := hbaseNew) (hI := hINew)
    (avoid := avoidNew avoid) (owns := ownsNew owns) sV weightV

end
end BiranII.NativeRetainedPlaneMovedWeightedVerticalAtlas
