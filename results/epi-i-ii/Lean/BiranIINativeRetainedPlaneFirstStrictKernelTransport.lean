import BiranIINativeRetainedPlaneFirstGluedIso
import BiranIIOriginalFirstPrebaseStrictOpenProductReadback
import BiranIIOriginalZeroCutOpenKernelIso

/-! Same actual retained GL₂ motion on the literal original first Rees
gluing and its literal absolute zero cut, strict open and schematic
image ideal. The same global E with every original labelled chart and
parameter arrow is retained in the result, not reselected. -/
namespace BiranII.NativeRetainedPlaneFirstStrictKernelTransport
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
open scoped AlgebraicGeometry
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
theorem actual_plane_first_glued_strict_kernel_transport
    (avoid : ∀ i l : ι, l ≠ i → Disjoint (Set.range (v i)) (Set.range (mOld l)))
    (owns : ∀ i : ι, Set.range (mOld i) ⊆ Set.range (v i)) :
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
    ∃ E : Z0 ≅ Z1,
      (∀ a : TOld, L0 a ≫ E.hom = (z a).hom ≫ L1 (σ a)) ∧
      (∀ a : TOld, L1 (σ a) ≫ E.inv = (z a).inv ≫ L0 a) ∧
      E.hom ≫ Q1 = Q0 ≫ (eProd).hom ∧
      E.inv ≫ Q0 = Q1 ≫ (eProd).inv ∧
      E.hom ≫ P1 = P0 ∧ E.inv ≫ P0 = P1 ∧
      ∃ C : pullback P0 z₀ ≅ pullback P1 z₀,
        C.hom ≫ pullback.fst P1 z₀ = pullback.fst P0 z₀ ≫ E.hom ∧
        C.hom ⁻¹ᵁ U1 = U0 ∧ J1.comap E.hom = J0 := by
  intro σ z Z0 Z1 Q0 Q1 L0 L1 P0 P1 U0 U1 J0 J1
  obtain ⟨E,hLeg,hLegInv,hQ,hQInv,hParam,hParamInv⟩ :=
    actual_plane_first_glued_iso k A v hv g p avoid owns
  have hP : E.hom ≫ P1 = P0 := hParam
  have hPInv : E.inv ≫ P0 = P1 := hParamInv
  let W0 := originalAbsoluteFirstCenterOffSupport (π := projF k) IOld
  let W1 := originalAbsoluteFirstCenterOffSupport (π := projF k) INew
  have hW : (eProd).hom ''ᵁ W0 = W1 := actual_plane_first_rees_off_image k g p
  have movedAvoid : ∀ i l : ι, l ≠ i →
      Disjoint (Set.range (vMoved i)) (Set.range (mNew l)) :=
    actual_plane_moved_avoid k A v g p avoid
  have movedOwns : ∀ i : ι, Set.range (mNew i) ⊆ Set.range (vMoved i) :=
    actual_plane_moved_owns k A v g p owns
  have hU0 : U0 = (pullback.fst P0 z₀ ≫ Q0) ⁻¹ᵁ W0 :=
    actual_original_first_prebase_strict_open_product_preimage
      (π := projF k) (A := A) (v := v) (hv := hv) (I := IOld)
      (p := mOld) (hbase := hbaseOld) (hI := hIOld) (avoid := avoid) (owns := owns)
  have hU1 : U1 = (pullback.fst P1 z₀ ≫ Q1) ⁻¹ᵁ W1 :=
    actual_original_first_prebase_strict_open_product_preimage
      (π := projF k) (A := A) (v := vMoved) (hv := hvMoved) (I := INew)
      (p := mNew) (hbase := hbaseNew) (hI := hINew) (avoid := movedAvoid) (owns := movedOwns)
  have hJ0 : J0 = ((((pullback.fst P0 z₀ ≫ Q0) ⁻¹ᵁ W0).ι) ≫ pullback.fst P0 z₀).ker :=
    actual_original_first_prebase_strict_ideal_product_preimage
      (π := projF k) (A := A) (v := v) (hv := hv) (I := IOld)
      (p := mOld) (hbase := hbaseOld) (hI := hIOld) (avoid := avoid) (owns := owns)
  have hJ1 : J1 = ((((pullback.fst P1 z₀ ≫ Q1) ⁻¹ᵁ W1).ι) ≫ pullback.fst P1 z₀).ker :=
    actual_original_first_prebase_strict_ideal_product_preimage
      (π := projF k) (A := A) (v := vMoved) (hv := hvMoved) (I := INew)
      (p := mNew) (hbase := hbaseNew) (hI := hINew) (avoid := movedAvoid) (owns := movedOwns)
  obtain ⟨C,_d,hC,hPre,_hd,_hDom,hKer⟩ :=
    actual_original_zero_cut_open_kernel_iso P0 P1 z₀ Q0 Q1 E eProd hP hQ W0 W1 hW
  have hStrictPre : C.hom ⁻¹ᵁ U1 = U0 :=
    (congrArg (fun V : (pullback P1 z₀).Opens => C.hom ⁻¹ᵁ V) hU1).trans
      (hPre.trans hU0.symm)
  have hStrictK : J1.comap E.hom = J0 :=
    (congrArg (fun J : Z1.IdealSheafData => J.comap E.hom) hJ1).trans
      (hKer.trans hJ0.symm)
  exact ⟨E,hLeg,hLegInv,hQ,hQInv,hP,hPInv,C,hC,hStrictPre,hStrictK⟩

end
end BiranII.NativeRetainedPlaneFirstStrictKernelTransport
