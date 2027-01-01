import BiranIINativeRetainedPlaneFirstRawMarkedChartIso

/-! The actual off-center chart of the original first Rees diagram.
The old open is carried to its actual image under the original product
isomorphism, using the exact raw tag transport. The source and target are
the literal original old/moved Piece and Component. -/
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

theorem actual_plane_first_raw_moved_off_tag
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (g : (k × k) ≃ₗ[k] (k × k)) [Finite ι] (p : ι → k × k)
    (R : {V : (ProdF k).Opens // V ≤ originalAbsoluteFirstCenterOffSupport (π := projF k) (actualPlaneZeroCenter k p)}) :
    let e := actualRetainedPlaneParameterIso k g
    let T := e.hom ''ᵁ R.val
    let hT : T ≤ originalAbsoluteFirstCenterOffSupport (π := projF k)
      (actualPlaneZeroCenter k (fun j => g (p j))) :=
      (e.hom.image_mono R.property).trans_eq (actual_plane_first_rees_off_image k g p)
    actualPlaneFirstRawMovedTagOf k A v hv g p
      (actualPlaneFirstReesTagOrderIso k A v hv g p ⟨Sum.inr R⟩) =
    (FirstCenterTag.off T hT : actualPlaneFirstRawMovedTag k A v hv g p) := by
  intro e T hT
  let W := originalAbsoluteFirstCenterOffSupport (π := projF k)
    (actualPlaneZeroCenter k (fun j => g (p j)))
  let U : ι → (ProdF k).Opens := actualPlaneFirstReesMovedAffineRange k A v hv g
  let U' : ι → (ProdF k).Opens := fun j =>
    Subtype.val (@originalFirstCenterAffineRange k (A j) _ _ _ (ProjF k)
      (actualPlaneFirstMovedAffineChart k A v g j)
      (actual_plane_first_moved_affine_chart_open k A v g j) (projF k)
      (actual_plane_first_moved_affine_chart_ground k A v hv g j))
  have hU : U = U' := funext (actual_plane_first_moved_raw_range k A v hv g)
  have hMove : actualPlaneFirstReesTagOrderIso k A v hv g p ⟨Sum.inr R⟩ =
      FirstCenterTag.off (U := U) (W := W) T hT := rfl
  calc
    _ = actualPlaneFirstRawMovedTagOf k A v hv g p
      (FirstCenterTag.off (U := U) (W := W) T hT) :=
        congrArg (actualPlaneFirstRawMovedTagOf k A v hv g p) hMove
    _ = _ := @cast_first_tag_off (ProdF k) ι U U' W hU
      (actual_plane_first_moved_raw_tag_eq k A v hv g p) T hT

def actualPlaneFirstOffRawChartIso
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (g : (k × k) ≃ₗ[k] (k × k)) [Finite ι] (p : ι → k × k)
    (R : {V : (ProdF k).Opens // V ≤ originalAbsoluteFirstCenterOffSupport (π := projF k) (actualPlaneZeroCenter k p)}) :
    {z : actualPlaneFirstOldPiece k A v hv p ⟨Sum.inr R⟩ ≅
      actualPlaneFirstNewPiece k A v hv g p
        (actualPlaneFirstReesTagOrderIso k A v hv g p ⟨Sum.inr R⟩) //
      z.hom ≫ actualPlaneFirstNewPieceMap k A v hv g p
        (actualPlaneFirstReesTagOrderIso k A v hv g p ⟨Sum.inr R⟩) =
      actualPlaneFirstOldPieceMap k A v hv p ⟨Sum.inr R⟩ ≫
        (actualRetainedPlaneParameterIso k g).hom} := by
  let a0 : actualPlaneFirstReesOldTag k A v hv p := ⟨Sum.inr R⟩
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
  let e := actualRetainedPlaneParameterIso k g
  let T : (ProdF k).Opens := e.hom ''ᵁ R.val
  have hT : T ≤ originalAbsoluteFirstCenterOffSupport (π := projF k) I1 :=
    (e.hom.image_mono R.property).trans_eq (actual_plane_first_rees_off_image k g p)
  have hTag : a1raw = (FirstCenterTag.off T hT : actualPlaneFirstRawMovedTag k A v hv g p) :=
    actual_plane_first_raw_moved_off_tag k A v hv g p R
  let z0 : actualPlaneFirstOldPiece k A v hv p a0 ≅ R.val.toScheme :=
    actualOriginalFirstRawOffPieceIso (projF k) A v hv I0 a0 R.val R.property rfl
  let z1 : actualPlaneFirstNewPiece k A v hv g p a1 ≅ T.toScheme :=
    actualOriginalFirstRawOffPieceIso (projF k) A vv hvv I1 a1raw T hT hTag
  let b := e.hom.isoImage R.val
  let m0 := actualPlaneFirstOldPieceMap k A v hv p a0
  let m1 := actualPlaneFirstNewPieceMap k A v hv g p a1
  have hz0 : z0.hom ≫ R.val.ι = m0 :=
    actual_original_first_raw_off_piece_iso_to_product (projF k) A v hv I0 a0 R.val R.property rfl
  have hz1 : z1.hom ≫ T.ι = m1 :=
    actual_original_first_raw_off_piece_iso_to_product (projF k) A vv hvv I1 a1raw T hT hTag
  have hb : b.hom ≫ T.ι = R.val.ι ≫ e.hom :=
    e.hom.isoImage_hom_ι R.val
  exact ⟨z0 ≪≫ b ≪≫ z1.symm,
    actual_raw_chart_composite_over_product z0 z1 b m0 R.val.ι m1 T.ι e hz0 hz1 hb⟩

end
end BiranII.NativeRetainedPlaneFirstAllTagChartIso
