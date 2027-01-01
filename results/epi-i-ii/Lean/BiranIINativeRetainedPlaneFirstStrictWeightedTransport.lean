import BiranIINativeRetainedPlaneFirstStrictKernelTransport
import BiranIINativeRetainedPlaneWeightedZeroRosterTransport

/-! The same actual marked GL₂ global first-Rees isomorphism, its literal
zero cut and actual strict image, with the exact original weighted JV
ideals and their restriction to the actual original strict subschemes.
The strict subscheme isomorphism lies over the actual retained plane
automorphism and preserves the original ground. All weights and labels
are retained; the global E is the very same native witness. -/
namespace BiranII.NativeRetainedPlaneFirstStrictWeightedTransport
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
local notation "TOld" => (actualPlaneFirstReesOldTag k A v hv p)
local notation "TNew" => (actualPlaneFirstRawMovedTag k A v hv g p)
local notation "tagMove" => (actualPlaneFirstRawTagEquiv k A v hv g p)
local notation "localMove" a:arg => (actualPlaneFirstAllTagChartIso k A v hv g p a)

local notation "PcOld" => (originalFirstReesPiece (π := projF k) (A := A) (v := v) (hv := hv) (I := IOld))
local notation "ZOld" av:arg ow:arg => (originalFirstGluedRees (π := projF k) (A := A) (v := v) (hv := hv) (I := IOld)
    (p := mOld) (hbase := hbaseOld) (hI := hIOld) (avoid := av) (owns := ow))
local notation "qOld" av:arg ow:arg => (originalFirstGluedToProduct (π := projF k) (A := A) (v := v) (hv := hv) (I := IOld)
    (p := mOld) (hbase := hbaseOld) (hI := hIOld) (avoid := av) (owns := ow))
local notation "legOld" av:arg ow:arg a:arg => (originalFirstGluedChart (π := projF k) (A := A) (v := v) (hv := hv) (I := IOld)
    (p := mOld) (hbase := hbaseOld) (hI := hIOld) (avoid := av) (owns := ow) a)

local notation "PcNew" => (originalFirstReesPiece (π := projF k) (A := A) (v := vMoved) (hv := hvMoved) (I := INew))
local notation "ZNew" av:arg ow:arg => (originalFirstGluedRees (π := projF k) (A := A) (v := vMoved) (hv := hvMoved) (I := INew)
    (p := mNew) (hbase := hbaseNew) (hI := hINew) (avoid := avoidNew av) (owns := ownsNew ow))
local notation "qNew" av:arg ow:arg => (originalFirstGluedToProduct (π := projF k) (A := A) (v := vMoved) (hv := hvMoved) (I := INew)
    (p := mNew) (hbase := hbaseNew) (hI := hINew) (avoid := avoidNew av) (owns := ownsNew ow))
local notation "legNew" av:arg ow:arg a:arg => (originalFirstGluedChart (π := projF k) (A := A) (v := vMoved) (hv := hvMoved) (I := INew)
    (p := mNew) (hbase := hbaseNew) (hI := hINew) (avoid := avoidNew av) (owns := ownsNew ow) a)
local notation "eProd" => (actualRetainedPlaneParameterIso k g)

local notation "PuOld" av:arg ow:arg => (originalGluedFirstToParameter (π := projF k) (A := A) (v := v) (hv := hv) (I := IOld)
    (p := mOld) (hbase := hbaseOld) (hI := hIOld) (avoid := av) (owns := ow))
local notation "StrictOpenOld" av:arg ow:arg => (originalFirstPrebaseStrictSurfaceOpen (π := projF k) (A := A) (v := v) (hv := hv) (I := IOld)
    (p := mOld) (hbase := hbaseOld) (hI := hIOld) (avoid := av) (owns := ow))
local notation "StrictIOld" av:arg ow:arg => (originalFirstPrebaseStrictSurfaceImageIdeal (π := projF k) (A := A) (v := v) (hv := hv) (I := IOld)
    (p := mOld) (hbase := hbaseOld) (hI := hIOld) (avoid := av) (owns := ow))

local notation "PuNew" av:arg ow:arg => (originalGluedFirstToParameter (π := projF k) (A := A) (v := vMoved) (hv := hvMoved) (I := INew)
    (p := mNew) (hbase := hbaseNew) (hI := hINew) (avoid := avoidNew av) (owns := ownsNew ow))
local notation "StrictOpenNew" av:arg ow:arg => (originalFirstPrebaseStrictSurfaceOpen (π := projF k) (A := A) (v := vMoved) (hv := hvMoved) (I := INew)
    (p := mNew) (hbase := hbaseNew) (hI := hINew) (avoid := avoidNew av) (owns := ownsNew ow))
local notation "StrictINew" av:arg ow:arg => (originalFirstPrebaseStrictSurfaceImageIdeal (π := projF k) (A := A) (v := vMoved) (hv := hvMoved) (I := INew)
    (p := mNew) (hbase := hbaseNew) (hI := hINew) (avoid := avoidNew av) (owns := ownsNew ow))
local notation "z₀" => (parameterZero (k := k))
local notation "baseFst" => (pullback.fst (projF k) (originalParameterProjection k))
theorem actual_plane_first_glued_strict_weighted_transport
    (avoid : ∀ i l : ι, l ≠ i → Disjoint (Set.range (v i)) (Set.range (mOld l)))
    (owns : ∀ i : ι, Set.range (mOld i) ⊆ Set.range (v i))
    (sV : Finset ι) (weightV : ι → ℕ) :
    let σ : TOld ≃ TNew := tagMove
    let z : ∀ a : TOld, PcOld a ≅ PcNew (σ a) := fun a => localMove a
    let Z0 : Scheme.{u} := ZOld avoid owns
    let Z1 : Scheme.{u} := ZNew avoid owns
    let Q0 : Z0 ⟶ ProdF k := qOld avoid owns
    let Q1 : Z1 ⟶ ProdF k := qNew avoid owns
    let L0 : ∀ a : TOld, PcOld a ⟶ Z0 := fun a => legOld avoid owns a
    let L1 : ∀ a : TNew, PcNew a ⟶ Z1 := fun a => legNew avoid owns a
    let P0 : Z0 ⟶ Spec (CommRingCat.of (Polynomial k)) := PuOld avoid owns
    let P1 : Z1 ⟶ Spec (CommRingCat.of (Polynomial k)) := PuNew avoid owns
    let U0 : (pullback P0 z₀).Opens := StrictOpenOld avoid owns
    let U1 : (pullback P1 z₀).Opens := StrictOpenNew avoid owns
    let J0 : Z0.IdealSheafData := StrictIOld avoid owns
    let J1 : Z1.IdealSheafData := StrictINew avoid owns
    let JV0 : Z0.IdealSheafData := ∏ i ∈ sV,
      (((originalSurfaceZeroRosterMark (π := projF k) (p := mOld) (hbase := hbaseOld) i).ker).comap Q0)^weightV i
    let JV1 : Z1.IdealSheafData := ∏ i ∈ sV,
      (((originalSurfaceZeroRosterMark (π := projF k) (p := mNew) (hbase := hbaseNew) i).ker).comap Q1)^weightV i
    let u0 : J0.subscheme ⟶ ProjF k := J0.subschemeι ≫ (Q0 ≫ baseFst)
    let u1 : J1.subscheme ⟶ ProjF k := J1.subschemeι ≫ (Q1 ≫ baseFst)
    ∃ E : Z0 ≅ Z1,
      (∀ a : TOld, L0 a ≫ E.hom = (z a).hom ≫ L1 (σ a)) ∧
      (∀ a : TOld, L1 (σ a) ≫ E.inv = (z a).inv ≫ L0 a) ∧
      E.hom ≫ Q1 = Q0 ≫ (eProd).hom ∧
      E.inv ≫ Q0 = Q1 ≫ (eProd).inv ∧
      E.hom ≫ P1 = P0 ∧ E.inv ≫ P0 = P1 ∧
      ∃ C : pullback P0 z₀ ≅ pullback P1 z₀,
        C.hom ≫ pullback.fst P1 z₀ = pullback.fst P0 z₀ ≫ E.hom ∧
        C.hom ⁻¹ᵁ U1 = U0 ∧
        J1.comap E.hom = J0 ∧ JV1.comap E.hom = JV0 ∧
        ∃ d : J0.subscheme ≅ J1.subscheme,
          d.hom ≫ J1.subschemeι = J0.subschemeι ≫ E.hom ∧
          (JV1.comap J1.subschemeι).comap d.hom = JV0.comap J0.subschemeι ∧
          d.hom ≫ u1 = u0 ≫ (actualRetainedPlaneIso k g).hom ∧
          d.hom ≫ (u1 ≫ projF k) = u0 ≫ projF k := by
  intro σ z Z0 Z1 Q0 Q1 L0 L1 P0 P1 U0 U1 J0 J1 JV0 JV1 u0 u1
  obtain ⟨E,hLeg,hLegInv,hQ,hQInv,hP,hPInv,C,hC,hPre,hI⟩ :=
    actual_plane_first_glued_strict_kernel_transport k A v hv g p avoid owns
  have hJV : JV1.comap E.hom = JV0 :=
    actual_plane_zero_roster_weighted_total_comap k g p E Q0 Q1 hQ sV weightV
  obtain ⟨d,hd,hWeighted⟩ :=
    actual_strict_image_weighted_subscheme_iso_of_comap E J0 JV0 J1 JV1 hI hJV
  have hFst : (eProd).hom ≫ baseFst = baseFst ≫ (actualRetainedPlaneIso k g).hom :=
    actual_plane_parameter_iso_fst k g
  have hSurface : d.hom ≫ u1 = u0 ≫ (actualRetainedPlaneIso k g).hom := by
    calc
      _ = (d.hom ≫ J1.subschemeι) ≫ (Q1 ≫ baseFst) := (Category.assoc _ _ _).symm
      _ = (J0.subschemeι ≫ E.hom) ≫ (Q1 ≫ baseFst) :=
        congrArg (fun m => m ≫ (Q1 ≫ baseFst)) hd
      _ = J0.subschemeι ≫ (E.hom ≫ (Q1 ≫ baseFst)) := Category.assoc _ _ _
      _ = J0.subschemeι ≫ ((E.hom ≫ Q1) ≫ baseFst) :=
        congrArg (fun m => J0.subschemeι ≫ m) (Category.assoc _ _ _).symm
      _ = J0.subschemeι ≫ ((Q0 ≫ (eProd).hom) ≫ baseFst) :=
        congrArg (fun m => J0.subschemeι ≫ (m ≫ baseFst)) hQ
      _ = J0.subschemeι ≫ (Q0 ≫ ((eProd).hom ≫ baseFst)) :=
        congrArg (fun m => J0.subschemeι ≫ m) (Category.assoc _ _ _)
      _ = J0.subschemeι ≫ (Q0 ≫ (baseFst ≫ (actualRetainedPlaneIso k g).hom)) :=
        congrArg (fun m => J0.subschemeι ≫ (Q0 ≫ m)) hFst
      _ = _ := by
        change _ = (J0.subschemeι ≫ (Q0 ≫ baseFst)) ≫ (actualRetainedPlaneIso k g).hom
        simp only [Category.assoc]
  have hGround : d.hom ≫ (u1 ≫ projF k) = u0 ≫ projF k := by
    calc
      _ = (d.hom ≫ u1) ≫ projF k := (Category.assoc _ _ _).symm
      _ = (u0 ≫ (actualRetainedPlaneIso k g).hom) ≫ projF k :=
        congrArg (fun m => m ≫ projF k) hSurface
      _ = u0 ≫ ((actualRetainedPlaneIso k g).hom ≫ projF k) := Category.assoc _ _ _
      _ = _ := congrArg (fun m => u0 ≫ m) (actual_retained_plane_iso_ground k g)
  exact ⟨E,hLeg,hLegInv,hQ,hQInv,hP,hPInv,C,hC,hPre,hI,hJV,d,hd,hWeighted,hSurface,hGround⟩

end
end BiranII.NativeRetainedPlaneFirstStrictWeightedTransport
