import BiranIINativeRetainedPlaneFirstStrictWeightedLineOnSameIso
import BiranIINativeSameLineIsoGroundSections
import BiranIINativeSchemeIsoPullbackCohomology

/-! On the exact same originally marked strict ordinary inner surface,
the native line isomorphism supplied for the same E,d gives both
section-dimension and genuine H¹-defect invariance. In §3 gamma is
h¹(B_i,L_i(k_i)), not a substituted jet quotient. The cohomology
comparison is the actual scheme-iso pullback comparison for that same
eM. It transfers finiteness rather than assuming all proper coherent
cohomology is finite. -/
namespace BiranII.NativeRetainedPlaneFirstStrictWeightedDefectTransport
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
open BiranII.NativeRetainedPlaneTwistAction BiranII.NativeOriginalWeightedLineIsoSquares
open BiranII.NativeRetainedPlaneTwistCofinal BiranII.NativeRetainedPlaneMovedWeightedVerticalAtlas
open EPI.ActualOpenDualFrame EPI.ActualNativeRegularIdealPullback EPI.ActualSiteTensorSection
open BiranII.NativeRetainedPlaneFirstStrictWeightedLineOnSameIso BiranII.NativeSameLineIsoGroundSections
open BiranII.NativeSchemeIsoPullbackCohomology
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
local notation "hbaseOld" => (fun i : ι => actual_polynomial_plane_mark_over_ground k (p i))
local notation "hbaseNew" => (fun i : ι => actual_polynomial_plane_mark_over_ground k (g (p i)))
local notation "IOld" => (actualPlaneZeroCenter k p)
local notation "INew" => (actualPlaneZeroCenter k (fun i => g (p i)))
local notation "hIOld" => (BiranII.NativeRetainedPlaneFirstGluedIso.actual_plane_zero_center_eq_raw k p)
local notation "hINew" => (BiranII.NativeRetainedPlaneFirstGluedIso.actual_plane_zero_center_eq_raw k (fun i => g (p i)))
local notation "avoidNew" av:arg => (actual_plane_moved_avoid k A v g p av)
local notation "ownsNew" ow:arg => (actual_plane_moved_owns k A v g p ow)

local notation "ZOld" av:arg ow:arg => (originalFirstGluedRees (π := projF k) (A := A) (v := v) (hv := hv) (I := IOld)
    (p := mOld) (hbase := hbaseOld) (hI := hIOld) (avoid := av) (owns := ow))
local notation "qOld" av:arg ow:arg => (originalFirstGluedToProduct (π := projF k) (A := A) (v := v) (hv := hv) (I := IOld)
    (p := mOld) (hbase := hbaseOld) (hI := hIOld) (avoid := av) (owns := ow))

local notation "ZNew" av:arg ow:arg => (originalFirstGluedRees (π := projF k) (A := A) (v := vMoved) (hv := hvMoved) (I := INew)
    (p := mNew) (hbase := hbaseNew) (hI := hINew) (avoid := avoidNew av) (owns := ownsNew ow))
local notation "qNew" av:arg ow:arg => (originalFirstGluedToProduct (π := projF k) (A := A) (v := vMoved) (hv := hvMoved) (I := INew)
    (p := mNew) (hbase := hbaseNew) (hI := hINew) (avoid := avoidNew av) (owns := ownsNew ow))

local notation "StrictIOld" av:arg ow:arg => (originalFirstPrebaseStrictSurfaceImageIdeal (π := projF k) (A := A) (v := v) (hv := hv) (I := IOld)
    (p := mOld) (hbase := hbaseOld) (hI := hIOld) (avoid := av) (owns := ow))

local notation "StrictINew" av:arg ow:arg => (originalFirstPrebaseStrictSurfaceImageIdeal (π := projF k) (A := A) (v := vMoved) (hv := hvMoved) (I := INew)
    (p := mNew) (hbase := hbaseNew) (hI := hINew) (avoid := avoidNew av) (owns := ownsNew ow))
local notation "baseFst" => (pullback.fst (projF k) (originalParameterProjection k))
local notation "HC" M:arg n:arg => (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M n)
private theorem actual_same_line_defect_transport
    (F : Type u) [Field F] {X0 X1 : Scheme.{u}} (d : X0 ≅ X1)
    (π0 : X0 ⟶ Spec (CommRingCat.of F)) (π1 : X1 ⟶ Spec (CommRingCat.of F))
    (hGround : d.hom ≫ π1 = π0)
    (M0 : X0.Modules) (M1 : X1.Modules)
    (eM : (Scheme.Modules.pullback d.hom).obj M1 ≅ M0) :
    let _ : X0.Over (Spec (CommRingCat.of F)) := ⟨π0⟩
    let _ : X1.Over (Spec (CommRingCat.of F)) := ⟨π1⟩
    Nonempty (HC M0 1 ≃ₗ[F] HC M1 1) ∧
      Module.finrank F (Γ(M0,⊤)) = Module.finrank F (Γ(M1,⊤)) ∧
      Module.finrank F (HC M0 1) = Module.finrank F (HC M1 1) ∧
      (FiniteDimensional F (HC M0 1) ↔ FiniteDimensional F (HC M1 1)) := by
  intro over0 over1
  let _ : X0.Over (Spec (CommRingCat.of F)) := over0
  let _ : X1.Over (Spec (CommRingCat.of F)) := over1
  let _ : d.hom.IsOver (Spec (CommRingCat.of F)) := ⟨hGround⟩
  obtain ⟨eΓ,_hRead⟩ :=
    actual_native_ground_sections_transport_of_same_line_iso F d π0 π1 hGround M0 M1 eM
  let eH := nativeSchemeIsoPullbackCohomologyEquiv F d M1 M0 eM.symm 1
  have hFinite : FiniteDimensional F (HC M0 1) ↔ FiniteDimensional F (HC M1 1) := by
    constructor
    · intro h
      let _ : Module.Finite F (HC M0 1) := h
      exact Module.Finite.equiv eH
    · intro h
      let _ : Module.Finite F (HC M1 1) := h
      exact Module.Finite.equiv eH.symm
  exact ⟨⟨eH⟩,eΓ.finrank_eq.symm,eH.finrank_eq,hFinite⟩

theorem actual_plane_first_strict_weighted_defect_dimensions_on_same_iso
    (avoid : ∀ i l : ι, l ≠ i → Disjoint (Set.range (v i)) (Set.range (mOld l)))
    (owns : ∀ i : ι, Set.range (mOld i) ⊆ Set.range (v i))
    (sV : Finset ι) (weightV : ι → ℕ) (n : ℕ) :
    let Z0 : Scheme.{u} := ZOld avoid owns
    let Z1 : Scheme.{u} := ZNew avoid owns
    let Q0 : Z0 ⟶ ProdF k := qOld avoid owns
    let Q1 : Z1 ⟶ ProdF k := qNew avoid owns
    let J0 : Z0.IdealSheafData := StrictIOld avoid owns
    let J1 : Z1.IdealSheafData := StrictINew avoid owns
    let JV0 : Z0.IdealSheafData := ∏ i ∈ sV,
      (((originalSurfaceZeroRosterMark (π := projF k) (p := mOld) (hbase := hbaseOld) i).ker).comap Q0)^weightV i
    let JV1 : Z1.IdealSheafData := ∏ i ∈ sV,
      (((originalSurfaceZeroRosterMark (π := projF k) (p := mNew) (hbase := hbaseNew) i).ker).comap Q1)^weightV i
    let u0 : J0.subscheme ⟶ ProjF k := J0.subschemeι ≫ (Q0 ≫ baseFst)
    let u1 : J1.subscheme ⟶ ProjF k := J1.subschemeι ≫ (Q1 ≫ baseFst)
    let D := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (n : ℤ)
    let M0 := siteTensor ((Scheme.Modules.pullback u0).obj D)
      ((Scheme.Modules.pullback J0.subschemeι).obj JV0.sheaf)
    let M1 := siteTensor ((Scheme.Modules.pullback u1).obj D)
      ((Scheme.Modules.pullback J1.subschemeι).obj JV1.sheaf)
    ∀ (E : Z0 ≅ Z1) (d : J0.subscheme ≅ J1.subscheme),
      d.hom ≫ J1.subschemeι = J0.subschemeι ≫ E.hom →
      d.hom ≫ u1 = u0 ≫ (actualRetainedPlaneIso k g).hom →
      JV1.comap E.hom = JV0 →
      d.hom ≫ (u1 ≫ projF k) = u0 ≫ projF k →
      let _ : J0.subscheme.Over (Spec (CommRingCat.of k)) := ⟨u0 ≫ projF k⟩
      let _ : J1.subscheme.Over (Spec (CommRingCat.of k)) := ⟨u1 ≫ projF k⟩
      Nonempty (HC M0 1 ≃ₗ[k] HC M1 1) ∧
        Module.finrank k (Γ(M0,⊤)) = Module.finrank k (Γ(M1,⊤)) ∧
        Module.finrank k (HC M0 1) = Module.finrank k (HC M1 1) ∧
        (FiniteDimensional k (HC M0 1) ↔ FiniteDimensional k (HC M1 1)) := by
  intro Z0 Z1 Q0 Q1 J0 J1 JV0 JV1 u0 u1 D M0 M1 E d hJ hSurface hJV hGround
  obtain ⟨_,⟨eM⟩⟩ :=
    actual_plane_first_strict_weighted_line_on_same_iso k A v hv g p avoid owns sV weightV n
      E d hJ hSurface hJV
  exact actual_same_line_defect_transport k d (u0 ≫ projF k) (u1 ≫ projF k)
    hGround M0 M1 eM

end
end BiranII.NativeRetainedPlaneFirstStrictWeightedDefectTransport
