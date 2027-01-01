import BiranIINativeRetainedPlaneFirstReesCharts

/-! Over the literal original affine coefficient ring A_i[τ], the old and
moved center ideals are equal by the verified actual chart movement.
Consequently their literal Rees Proj schemes are isomorphic over the same
coefficient ring and over the original absolute parameter product. -/
namespace BiranII.NativeRetainedPlaneFirstReesReindex
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open BiranII.NativeRetainedPlaneExtension BiranII.NativeRetainedPlaneFirstReesCharts
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFirstCenterChartRees
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w
local notation "ProjF" F:arg => (Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F))
local notation "projF" F:arg =>
  (Proj.toSpecCoeff (R := F) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F))
local notation "ProdF" F:arg => (pullback (projF F) (originalParameterProjection F))

abbrev actualPlaneFirstMarkedChartIdealOld
    (F : Type u) [Field F] {ι : Type w}
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF F)
    (hv : ∀ i, v i ≫ projF F = Spec.map (CommRingCat.ofHom (algebraMap F (A i))))
    (p : ι → F × F) (i : ι) : Ideal (Polynomial (A i)) :=
  @originalFirstCenterChartIdeal F (A i) _ _ _ (ProjF F) (v i) (projF F) (hv i)
    (actualPlaneZeroCenter F p)

abbrev actualPlaneFirstMarkedChartIdealNew
    (F : Type u) [Field F] [Infinite F] {ι : Type w}
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF F)
    (hv : ∀ i, v i ≫ projF F = Spec.map (CommRingCat.ofHom (algebraMap F (A i))))
    (g : (F × F) ≃ₗ[F] (F × F)) (p : ι → F × F) (i : ι) : Ideal (Polynomial (A i)) :=
  @originalFirstCenterChartIdeal F (A i) _ _ _ (ProjF F)
    (v i ≫ (actualRetainedPlaneIso F g).hom) (projF F)
    (@actual_plane_moved_affine_chart_ground F _ _ (A i) _ _ g (v i) (hv i))
    (actualPlaneZeroCenter F (fun j => g (p j)))

private theorem rees_proj_eq_iso_coeff {B : Type u} [CommRing B] {I K : Ideal B} (h : I = K) :
    (eqToIso (congrArg (fun Q : Ideal B => Proj (grade Q)) h)).hom ≫
      Proj.toSpecCoeff (R := B) (grade K) =
      Proj.toSpecCoeff (R := B) (grade I) := by
  subst K
  simp

def actualPlaneFirstMarkedReesChartIso
    (F : Type u) [Field F] [Infinite F] {ι : Type w}
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF F)
    (hv : ∀ i, v i ≫ projF F = Spec.map (CommRingCat.ofHom (algebraMap F (A i))))
    (g : (F × F) ≃ₗ[F] (F × F)) [Finite ι] (p : ι → F × F) (i : ι) :
    Proj (grade (actualPlaneFirstMarkedChartIdealOld F A v hv p i)) ≅
      Proj (grade (actualPlaneFirstMarkedChartIdealNew F A v hv g p i)) := by
  have h : actualPlaneFirstMarkedChartIdealOld F A v hv p i =
      actualPlaneFirstMarkedChartIdealNew F A v hv g p i :=
    (@actual_plane_first_center_chart_ideal_move F _ _ (A i) _ _ g (v i) (hv i) ι _ p).symm
  exact eqToIso (congrArg (fun Q : Ideal (Polynomial (A i)) => Proj (grade Q)) h)

theorem actual_plane_first_marked_rees_chart_iso_coeff
    (F : Type u) [Field F] [Infinite F] {ι : Type w}
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF F)
    (hv : ∀ i, v i ≫ projF F = Spec.map (CommRingCat.ofHom (algebraMap F (A i))))
    (g : (F × F) ≃ₗ[F] (F × F)) [Finite ι] (p : ι → F × F) (i : ι) :
    (actualPlaneFirstMarkedReesChartIso F A v hv g p i).hom ≫
      Proj.toSpecCoeff (R := Polynomial (A i)) (grade (actualPlaneFirstMarkedChartIdealNew F A v hv g p i)) =
    Proj.toSpecCoeff (R := Polynomial (A i)) (grade (actualPlaneFirstMarkedChartIdealOld F A v hv p i)) := by
  have h : actualPlaneFirstMarkedChartIdealOld F A v hv p i =
      actualPlaneFirstMarkedChartIdealNew F A v hv g p i :=
    (@actual_plane_first_center_chart_ideal_move F _ _ (A i) _ _ g (v i) (hv i) ι _ p).symm
  exact @rees_proj_eq_iso_coeff (Polynomial (A i)) _
    (actualPlaneFirstMarkedChartIdealOld F A v hv p i)
    (actualPlaneFirstMarkedChartIdealNew F A v hv g p i) h

theorem actual_plane_first_marked_rees_chart_iso_to_product
    (F : Type u) [Field F] [Infinite F] {ι : Type w}
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF F)
    (hv : ∀ i, v i ≫ projF F = Spec.map (CommRingCat.ofHom (algebraMap F (A i))))
    (g : (F × F) ≃ₗ[F] (F × F)) [Finite ι] (p : ι → F × F) (i : ι) :
    let hj' : (v i ≫ (actualRetainedPlaneIso F g).hom) ≫ projF F =
      Spec.map (CommRingCat.ofHom (algebraMap F (A i))) :=
      @actual_plane_moved_affine_chart_ground F _ _ (A i) _ _ g (v i) (hv i)
    (actualPlaneFirstMarkedReesChartIso F A v hv g p i).hom ≫
      (Proj.toSpecCoeff (R := Polynomial (A i)) (grade (actualPlaneFirstMarkedChartIdealNew F A v hv g p i)) ≫
        @originalSurfaceAffineParameterMap F (A i) _ _ _ (ProjF F)
          (v i ≫ (actualRetainedPlaneIso F g).hom) (projF F) hj') =
    (Proj.toSpecCoeff (R := Polynomial (A i)) (grade (actualPlaneFirstMarkedChartIdealOld F A v hv p i)) ≫
      @originalSurfaceAffineParameterMap F (A i) _ _ _ (ProjF F) (v i) (projF F) (hv i)) ≫
        (actualRetainedPlaneParameterIso F g).hom := by
  intro hj'
  let z := actualPlaneFirstMarkedReesChartIso F A v hv g p i
  let q0 := Proj.toSpecCoeff (R := Polynomial (A i))
    (grade (actualPlaneFirstMarkedChartIdealOld F A v hv p i))
  let q1 := Proj.toSpecCoeff (R := Polynomial (A i))
    (grade (actualPlaneFirstMarkedChartIdealNew F A v hv g p i))
  let j0 : Spec (CommRingCat.of (Polynomial (A i))) ⟶ ProdF F :=
    @originalSurfaceAffineParameterMap F (A i) _ _ _ (ProjF F) (v i) (projF F) (hv i)
  let j1 : Spec (CommRingCat.of (Polynomial (A i))) ⟶ ProdF F :=
    @originalSurfaceAffineParameterMap F (A i) _ _ _ (ProjF F)
      (v i ≫ (actualRetainedPlaneIso F g).hom) (projF F) hj'
  let e := actualRetainedPlaneParameterIso F g
  have hQ : z.hom ≫ q1 = q0 := actual_plane_first_marked_rees_chart_iso_coeff F A v hv g p i
  have hJ : j0 ≫ e.hom = j1 := @actual_plane_affine_parameter_chart_move F _ _ (A i) _ _ g (v i) (hv i)
  change z.hom ≫ (q1 ≫ j1) = (q0 ≫ j0) ≫ e.hom
  calc
    _ = (z.hom ≫ q1) ≫ j1 := (Category.assoc _ _ _).symm
    _ = q0 ≫ j1 := congrArg (fun f => f ≫ j1) hQ
    _ = q0 ≫ (j0 ≫ e.hom) := congrArg (fun f => q0 ≫ f) hJ.symm
    _ = _ := (Category.assoc _ _ _).symm

end
end BiranII.NativeRetainedPlaneFirstReesReindex
