import BiranIINativeRetainedPlaneFirstReesCharts
import BiranIIOriginalFirstCenterRelativeIndex

/-! The two actual original affine ranges and the entire off-center open.
All ground, affine coefficient, and chart arguments are explicit. This
isolates the exact original range theorem before reindexing the full roster. -/
namespace BiranII.NativeRetainedPlaneFirstReesReindex
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.NativeRetainedPlaneExtension BiranII.NativeRetainedPlaneFirstReesCharts
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstCenterAffineRange BiranII.OriginalAbsoluteFirstCenterCover
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w
local notation "ProjF" F:arg => (Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F))
local notation "projF" F:arg =>
  (Proj.toSpecCoeff (R := F) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F))
local notation "ProdF" F:arg => (pullback (projF F) (originalParameterProjection F))

def actualPlaneFirstReesOriginalAffineRange
    (F : Type u) [Field F] {ι : Type w}
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF F) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF F = Spec.map (CommRingCat.ofHom (algebraMap F (A i))))
    (i : ι) : (ProdF F).Opens :=
  Subtype.val (@originalFirstCenterAffineRange F (A i) _ _ _ (ProjF F) (v i) _ (projF F) (hv i))

def actualPlaneFirstReesMovedAffineRange
    (F : Type u) [Field F] [Infinite F] {ι : Type w}
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF F) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF F = Spec.map (CommRingCat.ofHom (algebraMap F (A i))))
    (g : (F × F) ≃ₗ[F] (F × F)) (i : ι) : (ProdF F).Opens := by
  let vv : Spec (CommRingCat.of (A i)) ⟶ ProjF F := v i ≫ (actualRetainedPlaneIso F g).hom
  let _ : IsOpenImmersion vv :=
    inferInstanceAs (IsOpenImmersion (v i ≫ (actualRetainedPlaneIso F g).hom))
  have hj : vv ≫ projF F = Spec.map (CommRingCat.ofHom (algebraMap F (A i))) :=
    @actual_plane_moved_affine_chart_ground F _ _ (A i) _ _ g (v i) (hv i)
  exact Subtype.val (@originalFirstCenterAffineRange F (A i) _ _ _ (ProjF F) vv _ (projF F) hj)

theorem actual_plane_first_rees_range_image
    (F : Type u) [Field F] [Infinite F] {ι : Type w}
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF F) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF F = Spec.map (CommRingCat.ofHom (algebraMap F (A i))))
    (g : (F × F) ≃ₗ[F] (F × F)) (i : ι) :
    (actualRetainedPlaneParameterIso F g).hom ''ᵁ actualPlaneFirstReesOriginalAffineRange F A v hv i =
      actualPlaneFirstReesMovedAffineRange F A v hv g i := by
  let vv : Spec (CommRingCat.of (A i)) ⟶ ProjF F := v i ≫ (actualRetainedPlaneIso F g).hom
  let _ : IsOpenImmersion vv :=
    inferInstanceAs (IsOpenImmersion (v i ≫ (actualRetainedPlaneIso F g).hom))
  have hj : vv ≫ projF F = Spec.map (CommRingCat.ofHom (algebraMap F (A i))) :=
    @actual_plane_moved_affine_chart_ground F _ _ (A i) _ _ g (v i) (hv i)
  let j : Spec (CommRingCat.of (Polynomial (A i))) ⟶ ProdF F :=
    @originalSurfaceAffineParameterMap F (A i) _ _ _ (ProjF F) (v i) (projF F) (hv i)
  let jj : Spec (CommRingCat.of (Polynomial (A i))) ⟶ ProdF F :=
    @originalSurfaceAffineParameterMap F (A i) _ _ _ (ProjF F) vv (projF F) hj
  let _ : IsOpenImmersion j := actual_surface_affine_parameter_open_immersion
    (k := F) (A := A i) (Y := ProjF F) (v := v i) (π := projF F) (hv := hv i)
  let _ : IsOpenImmersion jj := actual_surface_affine_parameter_open_immersion
    (k := F) (A := A i) (Y := ProjF F) (v := vv) (π := projF F) (hv := hj)
  let e := actualRetainedPlaneParameterIso F g
  change e.hom ''ᵁ (j ''ᵁ (⊤ : (Spec (CommRingCat.of (Polynomial (A i)))).Opens)) =
    jj ''ᵁ ⊤
  rw [← Scheme.Hom.comp_image]
  apply TopologicalSpace.Opens.ext
  change Set.image (j ≫ e.hom) (Set.univ : Set ↥(Spec (CommRingCat.of (Polynomial (A i))))) =
    Set.image jj Set.univ
  have hChart : j ≫ e.hom = jj :=
    @actual_plane_affine_parameter_chart_move F _ _ (A i) _ _ g (v i) (hv i)
  exact congrArg (fun f : Spec (CommRingCat.of (Polynomial (A i))) ⟶ ProdF F =>
    Set.image f Set.univ) hChart

theorem actual_plane_first_rees_off_image
    (F : Type u) [Field F] [Infinite F] {ι : Type w} [Finite ι]
    (g : (F × F) ≃ₗ[F] (F × F)) (p : ι → F × F) :
    (actualRetainedPlaneParameterIso F g).hom ''ᵁ
      (originalAbsoluteFirstCenterOffSupport (π := projF F) (actualPlaneZeroCenter F p)) =
      originalAbsoluteFirstCenterOffSupport (π := projF F)
        (actualPlaneZeroCenter F (fun j => g (p j))) := by
  let e := actualRetainedPlaneParameterIso F g
  let W0 := originalAbsoluteFirstCenterOffSupport (π := projF F) (actualPlaneZeroCenter F p)
  let W1 := originalAbsoluteFirstCenterOffSupport (π := projF F)
    (actualPlaneZeroCenter F (fun j => g (p j)))
  have hW : e.hom ⁻¹ᵁ W1 = W0 := actual_plane_zero_center_off_preimage F g p
  change e.hom ''ᵁ W0 = W1
  rw [← hW,Scheme.Hom.image_preimage_eq_opensRange_inf,Scheme.Hom.opensRange_of_isIso,top_inf_eq]

theorem actual_plane_first_rees_off_inv_image
    (F : Type u) [Field F] [Infinite F] {ι : Type w} [Finite ι]
    (g : (F × F) ≃ₗ[F] (F × F)) (p : ι → F × F) :
    (actualRetainedPlaneParameterIso F g).inv ''ᵁ
      (originalAbsoluteFirstCenterOffSupport (π := projF F)
        (actualPlaneZeroCenter F (fun j => g (p j)))) =
      originalAbsoluteFirstCenterOffSupport (π := projF F) (actualPlaneZeroCenter F p) := by
  let e := actualRetainedPlaneParameterIso F g
  let W0 := originalAbsoluteFirstCenterOffSupport (π := projF F) (actualPlaneZeroCenter F p)
  let W1 := originalAbsoluteFirstCenterOffSupport (π := projF F)
    (actualPlaneZeroCenter F (fun j => g (p j)))
  change e.inv ''ᵁ W1 = W0
  have hW : e.hom ''ᵁ W0 = W1 := actual_plane_first_rees_off_image F g p
  rw [← hW,← Scheme.Hom.comp_image]
  apply TopologicalSpace.Opens.ext
  change Set.image (e.hom ≫ e.inv) (W0 : Set ↥(ProdF F)) = (W0 : Set ↥(ProdF F))
  calc
    _ = Set.image (𝟙 (ProdF F)) (W0 : Set ↥(ProdF F)) :=
      congrArg (fun f : ProdF F ⟶ ProdF F => Set.image f (W0 : Set ↥(ProdF F))) e.hom_inv_id
    _ = _ := by
      change Set.image id (W0 : Set ↥(ProdF F)) = (W0 : Set ↥(ProdF F))
      exact Set.image_id _

end
end BiranII.NativeRetainedPlaneFirstReesReindex
