import BiranIINativeRetainedPlaneMarkedAction
import BiranIINativeOriginalParameterChartTransport
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! Same original plane, same first parameter, and same affine chart rings.
Moving the actual rational marks by the verified plane automorphism moves
their original parameter-zero center. In particular, the literal affine
Rees coefficient ideals calculated from the moved chart v ≫ e are equal
to the original ideals over the same ring A[τ]. This is a chart-level
comparison inside the original native gluing, not a new global blowup. -/
namespace BiranII.NativeRetainedPlaneFirstReesCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.ActualPolynomialPlaneRationalMarks
open BiranII.NativeRetainedPlaneExtension BiranII.NativeRetainedPlaneMarkedAction
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v
variable (k : Type u) [Field k] [Infinite k]
local notation "G" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "planeπ" => (Proj.toSpecCoeff (R := k) G)
local notation "t" => (originalParameterProjection k)
local notation "Xb" => (pullback planeπ t)
local notation "S" => (Spec (CommRingCat.of k))

private theorem plane_inv_ground (g : (k × k) ≃ₗ[k] (k × k)) :
    (actualRetainedPlaneIso k g).inv ≫ planeπ = planeπ := by
  calc
    _ = (actualRetainedPlaneIso k g).inv ≫ ((actualRetainedPlaneIso k g).hom ≫ planeπ) :=
      congrArg (fun a : Proj G ⟶ S => (actualRetainedPlaneIso k g).inv ≫ a)
        (actual_retained_plane_iso_ground k g).symm
    _ = _ := by rw [← Category.assoc,Iso.inv_hom_id,Category.id_comp]

def actualRetainedPlaneParameterIso (g : (k × k) ≃ₗ[k] (k × k)) :
    Xb ≅ Xb where
  hom := pullback.lift (pullback.fst planeπ t ≫ (actualRetainedPlaneIso k g).hom)
    (pullback.snd planeπ t) (by rw [Category.assoc,actual_retained_plane_iso_ground,pullback.condition])
  inv := pullback.lift (pullback.fst planeπ t ≫ (actualRetainedPlaneIso k g).inv)
    (pullback.snd planeπ t) (by rw [Category.assoc,plane_inv_ground,pullback.condition])
  hom_inv_id := by
    apply pullback.hom_ext <;> simp [Category.assoc]
  inv_hom_id := by
    apply pullback.hom_ext <;> simp [Category.assoc]

theorem actual_plane_parameter_iso_fst (g : (k × k) ≃ₗ[k] (k × k)) :
    (actualRetainedPlaneParameterIso k g).hom ≫ pullback.fst planeπ t =
      pullback.fst planeπ t ≫ (actualRetainedPlaneIso k g).hom :=
  pullback.lift_fst _ _ _

theorem actual_plane_parameter_iso_snd (g : (k × k) ≃ₗ[k] (k × k)) :
    (actualRetainedPlaneParameterIso k g).hom ≫ pullback.snd planeπ t = pullback.snd planeπ t :=
  pullback.lift_snd _ _ _

abbrev actualPlaneZeroRosterMark {ι : Type v} (p : ι → k × k) (i : ι) : S ⟶ Xb :=
  originalSurfaceZeroRosterMark (π := planeπ)
    (p := fun j => actualPolynomialPlaneMark k (p j))
    (hbase := fun j => actual_polynomial_plane_mark_over_ground k (p j)) i

abbrev actualPlaneZeroCenter {ι : Type v} (p : ι → k × k) :
    (pullback planeπ t).IdealSheafData :=
  ⨅ i, (actualPlaneZeroRosterMark k p i).ker

omit [Infinite k] in
private theorem actual_plane_zero_roster_mark_fst
    {ι : Type v} (p : ι → k × k) (i : ι) :
    actualPlaneZeroRosterMark k p i ≫ pullback.fst planeπ t =
      actualPolynomialPlaneMark k (p i) :=
  pullback.lift_fst _ _ _

omit [Infinite k] in
private theorem actual_plane_zero_roster_mark_snd
    {ι : Type v} (p : ι → k × k) (i : ι) :
    actualPlaneZeroRosterMark k p i ≫ pullback.snd planeπ t =
      Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k))) :=
  pullback.lift_snd _ _ _

theorem actual_plane_zero_roster_mark_move
    {ι : Type v} (g : (k × k) ≃ₗ[k] (k × k)) (p : ι → k × k) (i : ι) :
    actualPlaneZeroRosterMark k p i ≫ (actualRetainedPlaneParameterIso k g).hom =
      actualPlaneZeroRosterMark k (fun j => g (p j)) i := by
  apply pullback.hom_ext
  · rw [Category.assoc,actual_plane_parameter_iso_fst,← Category.assoc,
      actual_plane_zero_roster_mark_fst k p i,
      actual_plane_zero_roster_mark_fst k (fun j => g (p j)) i]
    exact actual_retained_plane_iso_mark k g (p i)
  · rw [Category.assoc,actual_plane_parameter_iso_snd,
      actual_plane_zero_roster_mark_snd k p i,
      actual_plane_zero_roster_mark_snd k (fun j => g (p j)) i]

omit [Infinite k] in
private theorem actual_plane_zero_roster_mark_closed {ι : Type v}
    (p : ι → k × k) (i : ι) : IsClosedImmersion (actualPlaneZeroRosterMark k p i) := by
  let b := pullback.fst planeπ t ≫ planeπ
  have hb : actualPlaneZeroRosterMark k p i ≫ b = 𝟙 S := by
    change actualPlaneZeroRosterMark k p i ≫ (pullback.fst planeπ t ≫ planeπ) = 𝟙 S
    rw [← Category.assoc,actual_plane_zero_roster_mark_fst k p i]
    exact actual_polynomial_plane_mark_over_ground k (p i)
  let _ : Subsingleton ↥S := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  exact isClosedImmersion_of_comp_eq_id b _ hb

private theorem actual_plane_zero_mark_ker_comap
    {ι : Type v} (g : (k × k) ≃ₗ[k] (k × k)) (p : ι → k × k) (i : ι) :
    (actualPlaneZeroRosterMark k (fun j => g (p j)) i).ker.comap
      (actualRetainedPlaneParameterIso k g).hom =
        (actualPlaneZeroRosterMark k p i).ker := by
  let _ : IsClosedImmersion (actualPlaneZeroRosterMark k (fun j => g (p j)) i) :=
    actual_plane_zero_roster_mark_closed k (fun j => g (p j)) i
  have h : IsPullback (actualPlaneZeroRosterMark k p i) (𝟙 S)
      (actualRetainedPlaneParameterIso k g).hom
      (actualPlaneZeroRosterMark k (fun j => g (p j)) i) :=
    IsPullback.of_vert_isIso ⟨by rw [Category.id_comp]; exact actual_plane_zero_roster_mark_move k g p i⟩
  calc
    _ = (pullback.fst (actualRetainedPlaneParameterIso k g).hom
          (actualPlaneZeroRosterMark k (fun j => g (p j)) i)).ker :=
      (ker_fst_of_isClosedImmersion
        (actualPlaneZeroRosterMark k (fun j => g (p j)) i)
        (actualRetainedPlaneParameterIso k g).hom).symm
    _ = (h.isoPullback.hom ≫ pullback.fst (actualRetainedPlaneParameterIso k g).hom
          (actualPlaneZeroRosterMark k (fun j => g (p j)) i)).ker :=
      (Scheme.Hom.ker_comp_of_isIso _ _).symm
    _ = _ := congrArg (fun a : S ⟶ Xb => a.ker) h.isoPullback_hom_fst

theorem actual_plane_zero_center_comap
    {ι : Type v} [Finite ι] (g : (k × k) ≃ₗ[k] (k × k)) (p : ι → k × k) :
    (actualPlaneZeroCenter k (fun j => g (p j))).comap (actualRetainedPlaneParameterIso k g).hom =
      actualPlaneZeroCenter k p := by
  let e := (actualRetainedPlaneParameterIso k g).hom
  let _ : IsOpenImmersion e := inferInstance
  let J (i : ι) : (pullback planeπ t).IdealSheafData :=
    (actualPlaneZeroRosterMark k (fun j => g (p j)) i).ker
  have hInf : (iInf J).comap e = ⨅ i, (J i).comap e := by
    apply Scheme.IdealSheafData.ext
    funext U
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (iInf J) e U,
      Scheme.IdealSheafData.ideal_iInf J,iInf_apply,Ideal.comap_iInf,
      Scheme.IdealSheafData.ideal_iInf,iInf_apply]
    exact congrArg (fun F : ι → Ideal Γ(Xb,U) => iInf F)
      (funext fun i => (Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (J i) e U).symm)
  change (iInf J).comap e = _
  rw [hInf]
  exact congrArg (fun F : ι → (pullback planeπ t).IdealSheafData => iInf F)
    (funext fun i => actual_plane_zero_mark_ker_comap k g p i)

theorem actual_plane_zero_center_off_preimage
    {ι : Type v} [Finite ι] (g : (k × k) ≃ₗ[k] (k × k)) (p : ι → k × k) :
    (actualRetainedPlaneParameterIso k g).hom ⁻¹ᵁ
      (actualPlaneZeroCenter k (fun j => g (p j))).support.compl =
      (actualPlaneZeroCenter k p).support.compl := by
  rw [← compl_support_comap,actual_plane_zero_center_comap]

theorem actual_plane_moved_affine_chart_ground
    (F : Type u) [Field F] [Infinite F] {A : Type u} [CommRing A] [Algebra F A]
    (g : (F × F) ≃ₗ[F] (F × F))
    (j : Spec (CommRingCat.of A) ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F))
    (hj : j ≫ Proj.toSpecCoeff (R := F) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F) =
      Spec.map (CommRingCat.ofHom (algebraMap F A))) :
    (j ≫ (actualRetainedPlaneIso F g).hom) ≫
        Proj.toSpecCoeff (R := F) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F) =
      Spec.map (CommRingCat.ofHom (algebraMap F A)) := by
  let projection := Proj.toSpecCoeff (R := F) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F)
  have hg : (actualRetainedPlaneIso F g).hom ≫ projection = projection :=
    actual_retained_plane_iso_ground F g
  have hJ : j ≫ projection = Spec.map (CommRingCat.ofHom (algebraMap F A)) := hj
  exact (Category.assoc j (actualRetainedPlaneIso F g).hom projection).trans
    ((congrArg (fun a : Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F) ⟶
      Spec (CommRingCat.of F) => j ≫ a) hg).trans hJ)


/- The concrete comparison is a specialization of the variable-scheme
theorems. All implicit field, affine coefficient, and surface arguments in
its native chart terms are explicit before invoking the ground proofs. -/
local notation "ProjF" F:arg => (Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F))
local notation "projF" F:arg =>
  (Proj.toSpecCoeff (R := F) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F))

theorem actual_plane_affine_parameter_chart_move
    (F : Type u) [Field F] [Infinite F] {A : Type u} [CommRing A] [Algebra F A]
    (g : (F × F) ≃ₗ[F] (F × F)) (j : Spec (CommRingCat.of A) ⟶ ProjF F)
    (hj : j ≫ projF F = Spec.map (CommRingCat.ofHom (algebraMap F A))) :
    let hj' : (j ≫ (actualRetainedPlaneIso F g).hom) ≫ projF F =
        Spec.map (CommRingCat.ofHom (algebraMap F A)) :=
      @actual_plane_moved_affine_chart_ground F _ _ A _ _ g j hj
    (@originalSurfaceAffineParameterMap F A _ _ _ (ProjF F) j (projF F) hj) ≫
        (actualRetainedPlaneParameterIso F g).hom =
      @originalSurfaceAffineParameterMap F A _ _ _ (ProjF F)
        (j ≫ (actualRetainedPlaneIso F g).hom) (projF F) hj' := by
  intro hj'
  exact @BiranII.NativeOriginalParameterChartTransport.actual_affine_parameter_chart_move_of_projections
    F A _ _ _ (ProjF F) (projF F) (actualRetainedPlaneIso F g).hom
    (actualRetainedPlaneParameterIso F g).hom j hj hj'
    (actual_plane_parameter_iso_fst F g) (actual_plane_parameter_iso_snd F g)

theorem actual_plane_first_center_chart_ideal_move
    (F : Type u) [Field F] [Infinite F] {A : Type u} [CommRing A] [Algebra F A]
    (g : (F × F) ≃ₗ[F] (F × F)) (j : Spec (CommRingCat.of A) ⟶ ProjF F)
    (hj : j ≫ projF F = Spec.map (CommRingCat.ofHom (algebraMap F A)))
    {ι : Type v} [Finite ι] (p : ι → F × F) :
    let hj' : (j ≫ (actualRetainedPlaneIso F g).hom) ≫ projF F =
        Spec.map (CommRingCat.ofHom (algebraMap F A)) :=
      @actual_plane_moved_affine_chart_ground F _ _ A _ _ g j hj
    @originalFirstCenterChartIdeal F A _ _ _ (ProjF F)
      (j ≫ (actualRetainedPlaneIso F g).hom) (projF F) hj'
      (actualPlaneZeroCenter F (fun i => g (p i))) =
    @originalFirstCenterChartIdeal F A _ _ _ (ProjF F) j (projF F) hj
      (actualPlaneZeroCenter F p) := by
  intro hj'
  exact @BiranII.NativeOriginalParameterChartTransport.actual_first_center_chart_ideal_move_of_projections
    F A _ _ _ (ProjF F) (projF F) (actualRetainedPlaneIso F g).hom
    (actualRetainedPlaneParameterIso F g).hom j hj hj'
    (actual_plane_parameter_iso_fst F g) (actual_plane_parameter_iso_snd F g)
    (actualPlaneZeroCenter F p) (actualPlaneZeroCenter F (fun i => g (p i)))
    (actual_plane_zero_center_comap F g p)
end
end BiranII.NativeRetainedPlaneFirstReesCharts
