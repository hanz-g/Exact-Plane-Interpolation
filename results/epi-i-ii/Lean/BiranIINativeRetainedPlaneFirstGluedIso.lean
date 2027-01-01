import BiranIINativeRetainedPlaneFirstAllTagChartIso
import BiranIIOriginalFirstGluedReesIsoOfChartTransport

/-! The actual original first Rees gluing for the same marked plane roster,
and the literal moved roster by the retained linear automorphism.
The global scheme isomorphism comes from the original first-Rees diagram:
all original marked/off chart legs, both base-product arrows, and the
actual common-parameter projections are retained. -/
namespace BiranII.NativeRetainedPlaneFirstGluedIso
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPI.ActualPolynomialPlaneRationalMarks
open BiranII.NativeRetainedPlaneExtension BiranII.NativeRetainedPlaneMarkedAction
open BiranII.NativeRetainedPlaneFirstReesCharts BiranII.NativeRetainedPlaneFirstReesReindex
open BiranII.NativeRetainedPlaneFirstAllTagChartIso
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalAbsoluteFirstCenterCover
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterRelativeIndex BiranII.OriginalFirstCenterRelativeSourceDiagram
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalFirstGluedReesIsoOfChartTransport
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
theorem actual_plane_zero_center_eq_raw
    (F : Type u) [Field F] {κ : Type w} (q : κ → F × F) :
    actualPlaneZeroCenter F q =
      ⨅ i, (originalSurfaceZeroRosterMark (π := projF F)
        (p := fun j => actualPolynomialPlaneMark F (q j))
        (hbase := fun j => actual_polynomial_plane_mark_over_ground F (q j)) i).ker := rfl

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
local notation "hIOld" => (actual_plane_zero_center_eq_raw k p)
local notation "hINew" => (actual_plane_zero_center_eq_raw k (fun i => g (p i)))
local notation "avoidNew" av:arg => (actual_plane_moved_avoid k A v g p av)
local notation "ownsNew" ow:arg => (actual_plane_moved_owns k A v g p ow)
local notation "TOld" => (actualPlaneFirstReesOldTag k A v hv p)
local notation "TNew" => (actualPlaneFirstRawMovedTag k A v hv g p)
local notation "tagMove" => (actualPlaneFirstRawTagEquiv k A v hv g p)
local notation "localMove" a:arg => (actualPlaneFirstAllTagChartIso k A v hv g p a)

local notation "PcOld" => (originalFirstReesPiece (π := projF k) (A := A) (v := v) (hv := hv) (I := IOld))
local notation "PbOld" => (originalFirstReesComponent (π := projF k) (A := A) (v := v) (hv := hv) (I := IOld))
local notation "ZOld" av:arg ow:arg => (originalFirstGluedRees (π := projF k) (A := A) (v := v) (hv := hv) (I := IOld)
    (p := mOld) (hbase := hbaseOld) (hI := hIOld) (avoid := av) (owns := ow))
local notation "qOld" av:arg ow:arg => (originalFirstGluedToProduct (π := projF k) (A := A) (v := v) (hv := hv) (I := IOld)
    (p := mOld) (hbase := hbaseOld) (hI := hIOld) (avoid := av) (owns := ow))
local notation "legOld" av:arg ow:arg a:arg => (originalFirstGluedChart (π := projF k) (A := A) (v := v) (hv := hv) (I := IOld)
    (p := mOld) (hbase := hbaseOld) (hI := hIOld) (avoid := av) (owns := ow) a)

local notation "PcNew" => (originalFirstReesPiece (π := projF k) (A := A) (v := vMoved) (hv := hvMoved) (I := INew))
local notation "PbNew" => (originalFirstReesComponent (π := projF k) (A := A) (v := vMoved) (hv := hvMoved) (I := INew))
local notation "ZNew" av:arg ow:arg => (originalFirstGluedRees (π := projF k) (A := A) (v := vMoved) (hv := hvMoved) (I := INew)
    (p := mNew) (hbase := hbaseNew) (hI := hINew) (avoid := avoidNew av) (owns := ownsNew ow))
local notation "qNew" av:arg ow:arg => (originalFirstGluedToProduct (π := projF k) (A := A) (v := vMoved) (hv := hvMoved) (I := INew)
    (p := mNew) (hbase := hbaseNew) (hI := hINew) (avoid := avoidNew av) (owns := ownsNew ow))
local notation "legNew" av:arg ow:arg a:arg => (originalFirstGluedChart (π := projF k) (A := A) (v := vMoved) (hv := hvMoved) (I := INew)
    (p := mNew) (hbase := hbaseNew) (hI := hINew) (avoid := avoidNew av) (owns := ownsNew ow) a)
local notation "eProd" => (actualRetainedPlaneParameterIso k g)
local notation "parameterSnd" => (pullback.snd (projF k) (originalParameterProjection k))
theorem actual_plane_first_glued_iso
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
    ∃ E : Z0 ≅ Z1,
      (∀ a : TOld, L0 a ≫ E.hom = (z a).hom ≫ L1 (σ a)) ∧
      (∀ a : TOld, L1 (σ a) ≫ E.inv = (z a).inv ≫ L0 a) ∧
      E.hom ≫ Q1 = Q0 ≫ (eProd).hom ∧
      E.inv ≫ Q0 = Q1 ≫ (eProd).inv ∧
      E.hom ≫ (Q1 ≫ parameterSnd) = Q0 ≫ parameterSnd ∧
      E.inv ≫ (Q0 ≫ parameterSnd) = Q1 ≫ parameterSnd := by
  intro σ z Z0 Z1 Q0 Q1 L0 L1
  have hz (a : TOld) :
      (z a).hom ≫ (PbNew (σ a) ≫ (σ a).baseOpen.ι) =
        (PbOld a ≫ a.baseOpen.ι) ≫ (eProd).hom :=
    actual_plane_first_all_tag_chart_iso_over_product k A v hv g p a
  have movedAvoid : ∀ i l : ι, l ≠ i →
      Disjoint (Set.range (vMoved i)) (Set.range (mNew l)) :=
    actual_plane_moved_avoid k A v g p avoid
  have movedOwns : ∀ i : ι, Set.range (mNew i) ⊆ Set.range (vMoved i) :=
    actual_plane_moved_owns k A v g p owns
  obtain ⟨E,hLeg,hLegInv,hHom,hInv⟩ :=
    actual_original_first_glued_rees_iso_of_chart_transport
      (projF k) A mOld mNew hbaseOld hbaseNew v vMoved hv hvMoved
      IOld INew hIOld hINew avoid movedAvoid owns movedOwns eProd σ z hz
      (actual_plane_first_rees_off_image k g p)
  have hS : (eProd).hom ≫ parameterSnd = parameterSnd :=
    actual_plane_parameter_iso_snd k g
  have hSInv : (eProd).inv ≫ parameterSnd = parameterSnd := by
    calc
      _ = (eProd).inv ≫ ((eProd).hom ≫ parameterSnd) :=
        congrArg (fun m => (eProd).inv ≫ m) hS.symm
      _ = _ := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  refine ⟨E,hLeg,hLegInv,hHom,hInv,?_,?_⟩
  · calc
      _ = (E.hom ≫ Q1) ≫ parameterSnd := (Category.assoc _ _ _).symm
      _ = (Q0 ≫ (eProd).hom) ≫ parameterSnd := congrArg (fun m => m ≫ parameterSnd) hHom
      _ = Q0 ≫ ((eProd).hom ≫ parameterSnd) := Category.assoc _ _ _
      _ = _ := congrArg (fun m => Q0 ≫ m) hS
  · calc
      _ = (E.inv ≫ Q0) ≫ parameterSnd := (Category.assoc _ _ _).symm
      _ = (Q1 ≫ (eProd).inv) ≫ parameterSnd := congrArg (fun m => m ≫ parameterSnd) hInv
      _ = Q1 ≫ ((eProd).inv ≫ parameterSnd) := Category.assoc _ _ _
      _ = _ := congrArg (fun m => Q1 ≫ m) hSInv

end
end BiranII.NativeRetainedPlaneFirstGluedIso
