import BiranIINativeRetainedPlaneFirstRosterOffFactor
import BiranIINativeRetainedPlaneFirstRawMovedPieces
import BiranIINativeRetainedPlaneFirstMarkedReesChartIso
import BiranIIOriginalFirstRawPieceTransport

/-! The marked tag of the literal first Rees diagram, transported through
the actual retained plane GL₂ automorphism. The old and moved raw pieces
are identified with the literal Rees Proj using their actual tag equality.
The middle isomorphism is the verified coefficient-ring Rees isomorphism.
Its composite with the two raw piece isomorphisms is over the actual base
product. No new point or chart is selected. -/
namespace BiranII.NativeRetainedPlaneFirstAllTagChartIso
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open BiranII.NativeRetainedPlaneExtension BiranII.NativeRetainedPlaneFirstReesCharts
open BiranII.NativeRetainedPlaneFirstReesReindex
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFirstCenterChartRees
open BiranII.OriginalFirstCenterAffineRange BiranII.OriginalAbsoluteFirstCenterCover
open BiranII.OriginalFirstCenterRelativeIndex BiranII.OriginalFirstCenterRelativeSourceDiagram
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalFirstRawPieceTransport
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w
local notation "ProjF" F:arg => (Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F))
local notation "projF" F:arg =>
  (Proj.toSpecCoeff (R := F) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F))
local notation "ProdF" F:arg => (pullback (projF F) (originalParameterProjection F))

theorem actual_plane_first_raw_moved_marked_tag
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (g : (k × k) ≃ₗ[k] (k × k)) [Finite ι] (p : ι → k × k) (i : ι) :
    actualPlaneFirstRawMovedTagOf k A v hv g p
      (actualPlaneFirstReesTagOrderIso k A v hv g p (FirstCenterTag.marked i)) =
    (FirstCenterTag.marked i : actualPlaneFirstRawMovedTag k A v hv g p) := by
  let W := originalAbsoluteFirstCenterOffSupport (π := projF k)
    (actualPlaneZeroCenter k (fun j => g (p j)))
  let U : ι → (ProdF k).Opens := actualPlaneFirstReesMovedAffineRange k A v hv g
  let U' : ι → (ProdF k).Opens := fun j =>
    Subtype.val (@originalFirstCenterAffineRange k (A j) _ _ _ (ProjF k)
      (actualPlaneFirstMovedAffineChart k A v g j)
      (actual_plane_first_moved_affine_chart_open k A v g j) (projF k)
      (actual_plane_first_moved_affine_chart_ground k A v hv g j))
  have hU : U = U' := funext (actual_plane_first_moved_raw_range k A v hv g)
  have hMove :
      actualPlaneFirstReesTagOrderIso k A v hv g p (FirstCenterTag.marked i) =
        FirstCenterTag.marked (U := U) (W := W) i :=
    actual_plane_first_rees_marked_tag_preserved k A v hv g p i
  calc
    _ = actualPlaneFirstRawMovedTagOf k A v hv g p
      (FirstCenterTag.marked (U := U) (W := W) i) :=
      congrArg (actualPlaneFirstRawMovedTagOf k A v hv g p) hMove
    _ = _ := @cast_first_tag_marked (ProdF k) ι U U' W hU
      (actual_plane_first_moved_raw_tag_eq k A v hv g p) i

theorem actual_raw_chart_composite_over_product
    {S T S' T' X Y : Scheme.{u}}
    (a : S ≅ S') (b : T ≅ T') (c : S' ≅ T')
    (f : S ⟶ X) (f' : S' ⟶ X) (t : T ⟶ Y) (t' : T' ⟶ Y)
    (e : X ≅ Y)
    (ha : a.hom ≫ f' = f) (hb : b.hom ≫ t' = t)
    (hc : c.hom ≫ t' = f' ≫ e.hom) :
    (a ≪≫ c ≪≫ b.symm).hom ≫ t = f ≫ e.hom := by
  have hb' : b.inv ≫ t = t' := by
    calc
      _ = b.inv ≫ (b.hom ≫ t') := congrArg (fun m => b.inv ≫ m) hb.symm
      _ = _ := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  calc
    _ = a.hom ≫ (c.hom ≫ (b.inv ≫ t)) := by
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    _ = a.hom ≫ (c.hom ≫ t') := congrArg (fun m => a.hom ≫ (c.hom ≫ m)) hb'
    _ = a.hom ≫ (f' ≫ e.hom) := congrArg (fun m => a.hom ≫ m) hc
    _ = (a.hom ≫ f') ≫ e.hom := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun m => m ≫ e.hom) ha

def actualPlaneFirstMarkedRawChartIso
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (g : (k × k) ≃ₗ[k] (k × k)) [Finite ι] (p : ι → k × k) (i : ι) :
    {z : actualPlaneFirstOldPiece k A v hv p (FirstCenterTag.marked i) ≅
      actualPlaneFirstNewPiece k A v hv g p
        (actualPlaneFirstReesTagOrderIso k A v hv g p (FirstCenterTag.marked i)) //
      z.hom ≫ actualPlaneFirstNewPieceMap k A v hv g p
        (actualPlaneFirstReesTagOrderIso k A v hv g p (FirstCenterTag.marked i)) =
      actualPlaneFirstOldPieceMap k A v hv p (FirstCenterTag.marked i) ≫
        (actualRetainedPlaneParameterIso k g).hom} := by
  let a0 : actualPlaneFirstReesOldTag k A v hv p := FirstCenterTag.marked i
  let a1 : actualPlaneFirstReesNewTag k A v hv g p :=
    actualPlaneFirstReesTagOrderIso k A v hv g p a0
  let a1raw : actualPlaneFirstRawMovedTag k A v hv g p :=
    actualPlaneFirstRawMovedTagOf k A v hv g p a1
  let vv : ∀ j, Spec (CommRingCat.of (A j)) ⟶ ProjF k :=
    actualPlaneFirstMovedAffineChart k A v g
  let _ : ∀ j, IsOpenImmersion (vv j) := actual_plane_first_moved_affine_chart_open k A v g
  let hvv : ∀ j, vv j ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A j))) :=
    actual_plane_first_moved_affine_chart_ground k A v hv g
  let I0 := actualPlaneZeroCenter k p
  let I1 := actualPlaneZeroCenter k (fun j => g (p j))
  have hTag : a1raw = (FirstCenterTag.marked i : actualPlaneFirstRawMovedTag k A v hv g p) :=
    actual_plane_first_raw_moved_marked_tag k A v hv g p i
  let z0 : actualPlaneFirstOldPiece k A v hv p a0 ≅
      Proj (grade (actualPlaneFirstMarkedChartIdealOld k A v hv p i)) :=
    actualOriginalFirstRawMarkedPieceIso (projF k) A v hv I0 a0 i rfl
  let z1 : actualPlaneFirstNewPiece k A v hv g p a1 ≅
      Proj (grade (actualPlaneFirstMarkedChartIdealNew k A v hv g p i)) :=
    actualOriginalFirstRawMarkedPieceIso (projF k) A vv hvv I1 a1raw i hTag
  let b := actualPlaneFirstMarkedReesChartIso k A v hv g p i
  let j0 : Spec (CommRingCat.of (Polynomial (A i))) ⟶ ProdF k :=
    @originalSurfaceAffineParameterMap k (A i) _ _ _ (ProjF k) (v i) (projF k) (hv i)
  let j1 : Spec (CommRingCat.of (Polynomial (A i))) ⟶ ProdF k :=
    @originalSurfaceAffineParameterMap k (A i) _ _ _ (ProjF k) (vv i) (projF k) (hvv i)
  let t0 := Proj.toSpecCoeff (R := Polynomial (A i))
    (grade (actualPlaneFirstMarkedChartIdealOld k A v hv p i)) ≫ j0
  let t1 := Proj.toSpecCoeff (R := Polynomial (A i))
    (grade (actualPlaneFirstMarkedChartIdealNew k A v hv g p i)) ≫ j1
  let m0 := actualPlaneFirstOldPieceMap k A v hv p a0
  let m1 := actualPlaneFirstNewPieceMap k A v hv g p a1
  let e := actualRetainedPlaneParameterIso k g
  have hz0 : z0.hom ≫ t0 = m0 :=
    actual_original_first_raw_marked_piece_iso_to_product (projF k) A v hv I0 a0 i rfl
  have hz1 : z1.hom ≫ t1 = m1 :=
    actual_original_first_raw_marked_piece_iso_to_product (projF k) A vv hvv I1 a1raw i hTag
  have hb : b.hom ≫ t1 = t0 ≫ e.hom :=
    actual_plane_first_marked_rees_chart_iso_to_product k A v hv g p i
  exact ⟨z0 ≪≫ b ≪≫ z1.symm, actual_raw_chart_composite_over_product z0 z1 b m0 t0 m1 t1 e hz0 hz1 hb⟩

end
end BiranII.NativeRetainedPlaneFirstAllTagChartIso
