import BiranIINativeRetainedPlaneFirstReesTagOrder
import BiranIIOriginalFirstCenterRelativeGlued

/-! Exact actual moved ownership/avoidance and the complete old off-source factor
into the true moved whole off-open; isolate these before the dependent new-piece
transport. The old pieces are the original native Rees diagram objects. -/
namespace BiranII.NativeRetainedPlaneFirstAllTagChartIso
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open EPI.ActualPolynomialPlaneRationalMarks
open BiranII.NativeRetainedPlaneExtension BiranII.NativeRetainedPlaneMarkedAction
open BiranII.NativeRetainedPlaneFirstReesCharts BiranII.NativeRetainedPlaneFirstReesReindex
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFirstCenterChartRees
open BiranII.OriginalFirstCenterAffineRange BiranII.OriginalAbsoluteFirstCenterCover
open BiranII.OriginalFirstCenterRelativeIndex BiranII.OriginalFirstCenterRelativeSourceDiagram
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w
local notation "ProjF" F:arg => (Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F))
local notation "projF" F:arg =>
  (Proj.toSpecCoeff (R := F) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F))
local notation "ProdF" F:arg => (pullback (projF F) (originalParameterProjection F))


private theorem scheme_range_comp_image {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g' : Y ⟶ Z) :
    Set.range (f ≫ g') = g' '' Set.range f := by
  rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp]

theorem actual_plane_moved_owns
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k)
    (g : (k × k) ≃ₗ[k] (k × k)) (p : ι → k × k)
    (owns : ∀ i : ι, Set.range (actualPolynomialPlaneMark k (p i)) ⊆ Set.range (v i)) :
    ∀ i : ι, Set.range (actualPolynomialPlaneMark k (g (p i))) ⊆
      Set.range (v i ≫ (actualRetainedPlaneIso k g).hom) := by
  intro i
  rw [← actual_retained_plane_iso_mark k g (p i),scheme_range_comp_image,scheme_range_comp_image]
  exact Set.image_mono (owns i)

theorem actual_plane_moved_avoid
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k)
    (g : (k × k) ≃ₗ[k] (k × k)) (p : ι → k × k)
    (avoid : ∀ i l : ι, l ≠ i →
      Disjoint (Set.range (v i)) (Set.range (actualPolynomialPlaneMark k (p l)))) :
    ∀ i l : ι, l ≠ i →
      Disjoint (Set.range (v i ≫ (actualRetainedPlaneIso k g).hom))
        (Set.range (actualPolynomialPlaneMark k (g (p l)))) := by
  intro i l hil
  rw [← actual_retained_plane_iso_mark k g (p l),scheme_range_comp_image,scheme_range_comp_image]
  exact Set.disjoint_image_of_injective (actualRetainedPlaneIso k g).hom.injective (avoid i l hil)

abbrev actualPlaneFirstOldPiece
    (k : Type u) [Field k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (p : ι → k × k) (a : actualPlaneFirstReesOldTag k A v hv p) : Scheme.{u} :=
  originalFirstReesPiece (π := projF k) (A := A) (v := v) (hv := hv)
    (I := actualPlaneZeroCenter k p) a

abbrev actualPlaneFirstOldPieceMap
    (k : Type u) [Field k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (p : ι → k × k) (a : actualPlaneFirstReesOldTag k A v hv p) :
    actualPlaneFirstOldPiece k A v hv p a ⟶ ProdF k :=
  originalFirstReesComponent (π := projF k) (A := A) (v := v) (hv := hv)
    (I := actualPlaneZeroCenter k p) a ≫ a.baseOpen.ι

theorem actual_plane_first_off_factor_to_moved_off
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (g : (k × k) ≃ₗ[k] (k × k)) [Finite ι] (p : ι → k × k)
    (R : {V : (ProdF k).Opens // V ≤ (originalAbsoluteFirstCenterOffSupport (π := projF k) (actualPlaneZeroCenter k p))}) :
    ∃ t : actualPlaneFirstOldPiece k A v hv p ⟨Sum.inr R⟩ ⟶ (originalAbsoluteFirstCenterOffSupport (π := projF k) (actualPlaneZeroCenter k (fun j => g (p j)))).toScheme,
      t ≫ (originalAbsoluteFirstCenterOffSupport (π := projF k) (actualPlaneZeroCenter k (fun j => g (p j)))).ι = actualPlaneFirstOldPieceMap k A v hv p ⟨Sum.inr R⟩ ≫ (actualRetainedPlaneParameterIso k g).hom := by
  let e := actualRetainedPlaneParameterIso k g
  let W1 := (originalAbsoluteFirstCenterOffSupport (π := projF k) (actualPlaneZeroCenter k (fun j => g (p j))))
  let hR : e.hom ''ᵁ R.val ≤ W1 :=
    (e.hom.image_mono R.property).trans_eq
      (actual_plane_first_rees_off_image k g p)
  refine ⟨(e.hom.isoImage R.val).hom ≫ (ProdF k).homOfLE hR,?_⟩
  change ((e.hom.isoImage R.val).hom ≫ (ProdF k).homOfLE hR) ≫ W1.ι =
    (𝟙 _ ≫ R.val.ι) ≫ e.hom
  rw [Category.assoc,(ProdF k).homOfLE_ι,Category.id_comp]
  exact e.hom.isoImage_hom_ι R.val

end
end BiranII.NativeRetainedPlaneFirstAllTagChartIso
