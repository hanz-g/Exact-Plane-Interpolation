import BiranIINativeRetainedPlaneFirstRawOffChartIso

/-! All literal original first-Rees tags have the actual local isomorphism
over the original product. Only the two already checked marked/off branch
data are joined. A raw tag equivalence carries the exact original moved
diagram (rather than an abstract tag with a definitionally similar range). -/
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

def actualPlaneFirstAllTagChartIsoData
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (g : (k × k) ≃ₗ[k] (k × k)) [Finite ι] (p : ι → k × k)
    (a : actualPlaneFirstReesOldTag k A v hv p) :
    {z : actualPlaneFirstOldPiece k A v hv p a ≅
      actualPlaneFirstNewPiece k A v hv g p (actualPlaneFirstReesTagOrderIso k A v hv g p a) //
      z.hom ≫ actualPlaneFirstNewPieceMap k A v hv g p (actualPlaneFirstReesTagOrderIso k A v hv g p a) =
      actualPlaneFirstOldPieceMap k A v hv p a ≫ (actualRetainedPlaneParameterIso k g).hom} := by
  rcases a with ⟨i | R⟩
  · exact actualPlaneFirstMarkedRawChartIso k A v hv g p i
  · exact actualPlaneFirstOffRawChartIso k A v hv g p R

def actualPlaneFirstAllTagChartIso
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (g : (k × k) ≃ₗ[k] (k × k)) [Finite ι] (p : ι → k × k)
    (a : actualPlaneFirstReesOldTag k A v hv p) :
    actualPlaneFirstOldPiece k A v hv p a ≅
      actualPlaneFirstNewPiece k A v hv g p (actualPlaneFirstReesTagOrderIso k A v hv g p a) :=
  (actualPlaneFirstAllTagChartIsoData k A v hv g p a).val

theorem actual_plane_first_all_tag_chart_iso_over_product
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (g : (k × k) ≃ₗ[k] (k × k)) [Finite ι] (p : ι → k × k)
    (a : actualPlaneFirstReesOldTag k A v hv p) :
    (actualPlaneFirstAllTagChartIso k A v hv g p a).hom ≫
      actualPlaneFirstNewPieceMap k A v hv g p (actualPlaneFirstReesTagOrderIso k A v hv g p a) =
    actualPlaneFirstOldPieceMap k A v hv p a ≫ (actualRetainedPlaneParameterIso k g).hom :=
  (actualPlaneFirstAllTagChartIsoData k A v hv g p a).property

theorem actual_plane_first_all_tag_chart_inverse_over_product
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (g : (k × k) ≃ₗ[k] (k × k)) [Finite ι] (p : ι → k × k)
    (a : actualPlaneFirstReesOldTag k A v hv p) :
    (actualPlaneFirstAllTagChartIso k A v hv g p a).inv ≫ actualPlaneFirstOldPieceMap k A v hv p a =
      actualPlaneFirstNewPieceMap k A v hv g p (actualPlaneFirstReesTagOrderIso k A v hv g p a) ≫
        (actualRetainedPlaneParameterIso k g).inv := by
  let z := actualPlaneFirstAllTagChartIso k A v hv g p a
  let t := actualPlaneFirstOldPieceMap k A v hv p a
  let t' := actualPlaneFirstNewPieceMap k A v hv g p (actualPlaneFirstReesTagOrderIso k A v hv g p a)
  let e := actualRetainedPlaneParameterIso k g
  have h : z.hom ≫ t' = t ≫ e.hom :=
    actual_plane_first_all_tag_chart_iso_over_product k A v hv g p a
  change z.inv ≫ t = t' ≫ e.inv
  calc
    _ = (z.inv ≫ (t ≫ e.hom)) ≫ e.inv := by
      simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]
    _ = (z.inv ≫ (z.hom ≫ t')) ≫ e.inv :=
      congrArg (fun f => (z.inv ≫ f) ≫ e.inv) h.symm
    _ = _ := by rw [← Category.assoc z.inv z.hom t',Iso.inv_hom_id,Category.id_comp]

def actualPlaneFirstRawTagEquiv
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (g : (k × k) ≃ₗ[k] (k × k)) [Finite ι] (p : ι → k × k) :
    actualPlaneFirstReesOldTag k A v hv p ≃ actualPlaneFirstRawMovedTag k A v hv g p :=
  (actualPlaneFirstReesTagOrderIso k A v hv g p).toEquiv.trans
    (Equiv.cast (actual_plane_first_moved_raw_tag_eq k A v hv g p))

theorem actual_plane_first_raw_tag_equiv_apply
    (k : Type u) [Field k] [Infinite k] {ι : Type w} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF k) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF k = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (g : (k × k) ≃ₗ[k] (k × k)) [Finite ι] (p : ι → k × k)
    (a : actualPlaneFirstReesOldTag k A v hv p) :
    actualPlaneFirstRawTagEquiv k A v hv g p a =
    actualPlaneFirstRawMovedTagOf k A v hv g p (actualPlaneFirstReesTagOrderIso k A v hv g p a) := rfl

end
end BiranII.NativeRetainedPlaneFirstAllTagChartIso
