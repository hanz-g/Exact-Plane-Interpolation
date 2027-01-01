import BiranIINativeRetainedPlaneFirstReesTagOrder
import BiranIIOriginalFirstCenterRelativeGlued

/-! The moved affine chart and the plane automorphism require Infinite k. The ground and open immersion proofs and the tag equality specify the moved Piece and Component. -/
namespace BiranII.NativeRetainedPlaneFirstAllTagChartIso
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.NativeRetainedPlaneExtension BiranII.NativeRetainedPlaneFirstReesCharts
open BiranII.NativeRetainedPlaneFirstReesReindex
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeSourceDiagram BiranII.OriginalFirstCenterRelativeGlued
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w
local notation "ProjF" F:arg => (Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F))
local notation "projF" F:arg =>
  (Proj.toSpecCoeff (R := F) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F))
local notation "ProdF" F:arg => (pullback (projF F) (originalParameterProjection F))


abbrev actualPlaneFirstMovedAffineChart
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k)
    (g : (k × k) ≃ₗ[k] (k × k)) (i : ι) :
    Spec (CommRingCat.of (A i)) ⟶ ProjF k :=
  v i ≫ (actualRetainedPlaneIso k g).hom

theorem actual_plane_first_moved_affine_chart_open
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k) [∀ i, IsOpenImmersion (v i)]
    (g : (k × k) ≃ₗ[k] (k × k)) :
    ∀ i : ι, IsOpenImmersion (actualPlaneFirstMovedAffineChart k A v g i) :=
  fun i => inferInstanceAs (IsOpenImmersion (v i ≫ (actualRetainedPlaneIso k g).hom))

theorem actual_plane_first_moved_affine_chart_ground
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k)
    (hv : ∀ i, v i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (g : (k × k) ≃ₗ[k] (k × k)) :
    ∀ i : ι, actualPlaneFirstMovedAffineChart k A v g i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))) :=
  fun i => @actual_plane_moved_affine_chart_ground k _ _ (A i) _ _ g (v i) (hv i)

theorem actual_plane_first_moved_raw_range
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (g : (k × k) ≃ₗ[k] (k × k)) (i : ι) :
    actualPlaneFirstReesMovedAffineRange k A v hv g i =
      Subtype.val (@originalFirstCenterAffineRange k (A i) _ _ _ (ProjF k)
        (actualPlaneFirstMovedAffineChart k A v g i)
        (actual_plane_first_moved_affine_chart_open k A v g i) (projF k) (actual_plane_first_moved_affine_chart_ground k A v hv g i)) := by
  rfl

abbrev actualPlaneFirstRawMovedTag
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (g : (k × k) ≃ₗ[k] (k × k)) (p : ι → k × k) : Type (max u w) := by
  let _ : ∀ i : ι, IsOpenImmersion (actualPlaneFirstMovedAffineChart k A v g i) :=
    actual_plane_first_moved_affine_chart_open k A v g
  exact ActualFirstGlueTag (π := projF k) (A := A)
    (v := actualPlaneFirstMovedAffineChart k A v g) (hv := actual_plane_first_moved_affine_chart_ground k A v hv g)
    (I := actualPlaneZeroCenter k (fun i => g (p i)))

theorem actual_plane_first_moved_raw_tag_eq
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (g : (k × k) ≃ₗ[k] (k × k)) (p : ι → k × k) :
    actualPlaneFirstReesNewTag k A v hv g p = actualPlaneFirstRawMovedTag k A v hv g p := by
  let W := originalAbsoluteFirstCenterOffSupport (π := projF k)
    (actualPlaneZeroCenter k (fun i => g (p i)))
  let U : ι → (ProdF k).Opens := actualPlaneFirstReesMovedAffineRange k A v hv g
  let U' : ι → (ProdF k).Opens := fun i =>
    Subtype.val (@originalFirstCenterAffineRange k (A i) _ _ _ (ProjF k)
      (actualPlaneFirstMovedAffineChart k A v g i)
      (actual_plane_first_moved_affine_chart_open k A v g i) (projF k) (actual_plane_first_moved_affine_chart_ground k A v hv g i))
  have hU : U = U' := funext (actual_plane_first_moved_raw_range k A v hv g)
  change FirstCenterTag U W = FirstCenterTag U' W
  exact congrArg (fun V : ι → (ProdF k).Opens => FirstCenterTag V W) hU

abbrev actualPlaneFirstRawMovedTagOf
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (g : (k × k) ≃ₗ[k] (k × k)) (p : ι → k × k)
    (a : actualPlaneFirstReesNewTag k A v hv g p) : actualPlaneFirstRawMovedTag k A v hv g p :=
  cast (actual_plane_first_moved_raw_tag_eq k A v hv g p) a

abbrev actualPlaneFirstNewPiece
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (g : (k × k) ≃ₗ[k] (k × k)) (p : ι → k × k)
    (a : actualPlaneFirstReesNewTag k A v hv g p) : Scheme.{u} := by
  let _ : ∀ i : ι, IsOpenImmersion (actualPlaneFirstMovedAffineChart k A v g i) :=
    actual_plane_first_moved_affine_chart_open k A v g
  exact originalFirstReesPiece (π := projF k) (A := A)
    (v := actualPlaneFirstMovedAffineChart k A v g) (hv := actual_plane_first_moved_affine_chart_ground k A v hv g)
    (I := actualPlaneZeroCenter k (fun i => g (p i)))
    (actualPlaneFirstRawMovedTagOf k A v hv g p a)

abbrev actualPlaneFirstNewPieceMap
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (g : (k × k) ≃ₗ[k] (k × k)) (p : ι → k × k)
    (a : actualPlaneFirstReesNewTag k A v hv g p) :
    actualPlaneFirstNewPiece k A v hv g p a ⟶ ProdF k := by
  let _ : ∀ i : ι, IsOpenImmersion (actualPlaneFirstMovedAffineChart k A v g i) :=
    actual_plane_first_moved_affine_chart_open k A v g
  let a' := actualPlaneFirstRawMovedTagOf k A v hv g p a
  exact originalFirstReesComponent (π := projF k) (A := A)
    (v := actualPlaneFirstMovedAffineChart k A v g) (hv := actual_plane_first_moved_affine_chart_ground k A v hv g)
    (I := actualPlaneZeroCenter k (fun i => g (p i))) a' ≫ a'.baseOpen.ι

end
end BiranII.NativeRetainedPlaneFirstAllTagChartIso
