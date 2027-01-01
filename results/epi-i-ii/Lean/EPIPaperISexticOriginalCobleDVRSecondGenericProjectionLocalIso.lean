import EPIPaperISexticOriginalCobleDVRFirstGenericFibre

/-! Genuine generic principal-open geometry of the original second blowup. We use the
ring-generic principal Rees comparison only for the actual same centre, with no alternate blowup
model. -/
noncomputable section
namespace EPI.ActualNativeUnitReesProjection
open AlgebraicGeometry CategoryTheory
open BiranII
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_native_rees_projection_isIso_of_unit_ideal {R : Type u} [CommRing R]
    (J : Ideal R) (hJ : J=⊤) : IsIso (reesProjToBaseSpec J) := by
  let p := Proj.toSpecCoeff (R := R) (reesAlgebra.grade J)
  have h1 : (1:R) ∈ J := by rw [hJ]; exact Submodule.mem_top
  have hOff := BiranII.AffineReesPrincipalOffCenter.actual_affine_rees_restrict_basic_open_isIso J 1 h1
  rw [PrimeSpectrum.basicOpen_one] at hOff
  let _ : IsIso (morphismRestrict p ⊤) := hOff
  let _ : IsIso (p ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)).ι := by
    rw [Scheme.Hom.preimage_top]
    exact inferInstanceAs (IsIso ((Proj (reesAlgebra.grade J)).topIso.hom))
  let _ : IsIso (⊤ : (Spec (CommRingCat.of R)).Opens).ι :=
    inferInstanceAs (IsIso ((Spec (CommRingCat.of R)).topIso.hom))
  have hComp : IsIso ((p ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)).ι ≫ p) := by
    rw [← morphismRestrict_ι]
    infer_instance
  let _ : IsIso ((p ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)).ι ≫ p) := hComp
  have hp : IsIso p := IsIso.of_isIso_comp_left ((p ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)).ι) p
  have he : reesProjToBaseSpec J = p := by
    unfold reesProjToBaseSpec p
    rw [Proj.toSpecCoeff_def]
    exact congrArg (fun r : R →+* reesAlgebra.grade J 0 =>
      Proj.toSpecZero (reesAlgebra.grade J) ≫ Spec.map (CommRingCat.ofHom r))
      (RingHom.ext (reesAlgebra.gradeZeroEquiv_apply J))
  exact (congrArg (fun f => IsIso f) he).mpr hp

end EPI.ActualNativeUnitReesProjection

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite BiranII
open EPI.ActualNativeUnitReesProjection
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev r := originalCobleDVRFirstCoefficientProjection K v
private abbrev π := originalCobleDVRSecondGlobalProjection K v

theorem original_coble_actual_second_generic_open_is_first_preimage :
    originalCobleDVRSecondGenericOpen K v = (π K v) ⁻¹ᵁ originalCobleDVRFirstGenericOpen K v := by
  let s := (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries K))).inv PowerSeries.X
  have h : (originalCobleDVRSecondCoefficientProjection K v).appTop s =
      (π K v).appTop ((r K v).appTop s) := rfl
  exact (congrArg (fun t => (OriginalCobleDVRSecondGlobalRees K v).basicOpen t) h).trans
    ((π K v).preimage_basicOpen_top ((r K v).appTop s)).symm

theorem original_coble_actual_second_affine_tau_mem_center (U : (F K v).affineOpens) :
    originalCobleDVRSecondAffineTau K v U ∈ (originalCobleDVRSecondCenter K v).ideal U :=
  originalCobleDVRSecondAffineTau_mem_center K v U

theorem original_coble_actual_second_center_unit_on_first_generic_affine
    (U : (F K v).affineOpens) (hU : U.val ≤ originalCobleDVRFirstGenericOpen K v) :
    (originalCobleDVRSecondCenter K v).ideal U = ⊤ := by
  let V := originalCobleDVRFirstGenericOpen K v
  let s := originalCobleDVRFirstGlobalParameter K v
  let n : op (⊤ : (F K v).Opens) ⟶ op V := (homOfLE le_top).op
  let n' : op V ⟶ op U.val := (homOfLE hU).op
  let j : op (⊤ : (F K v).Opens) ⟶ op U.val := (homOfLE le_top).op
  have hV : IsUnit ((F K v).presheaf.map n s) :=
    (F K v).toRingedSpace.isUnit_res_basicOpen s
  have hMap : (F K v).presheaf.map n' ((F K v).presheaf.map n s) =
      (F K v).presheaf.map j s := by
    have he : n ≫ n' = j := Subsingleton.elim _ _
    exact (congrArg (fun k => k s) ((F K v).presheaf.map_comp n n').symm).trans
      (congrArg (fun f => ((F K v).presheaf.map f) s) he)
  have hU' : IsUnit ((F K v).presheaf.map j s) := hMap ▸ hV.map ((F K v).presheaf.map n').hom
  have hTau : originalCobleDVRSecondAffineTau K v U = (F K v).presheaf.map j s := rfl
  exact Ideal.eq_top_of_isUnit_mem _ (original_coble_actual_second_affine_tau_mem_center K v U)
    (hTau.symm ▸ hU')

theorem original_coble_actual_second_projection_iso_on_first_generic_affine
    (U : (F K v).affineOpens) (hU : U.val ≤ originalCobleDVRFirstGenericOpen K v) :
    IsIso (morphismRestrict (π K v) U.val) := by
  let J := (originalCobleDVRSecondCenter K v).ideal U
  let _ : IsIso (reesProjToBaseSpec J) :=
    actual_native_rees_projection_isIso_of_unit_ideal J
      (original_coble_actual_second_center_unit_on_first_generic_affine K v U hU)
  let q := originalCobleDVRSecondNativeAffineReesToOpen K v U
  let _ : IsIso q := by
    change IsIso (reesProjToBaseSpec J ≫ U.property.isoSpec.inv)
    infer_instance
  let H := originalCobleDVRSecondGlobalReesChart_cartesian K v U
  let H' := isPullback_morphismRestrict (π K v) U.val
  let e : OriginalCobleDVRSecondNativeAffineRees K v U ≅ ((π K v) ⁻¹ᵁ U.val).toScheme :=
    H.isoIsPullback _ _ H'
  have he : e.hom ≫ morphismRestrict (π K v) U.val = q :=
    H.isoIsPullback_hom_fst _ _ H'
  let _ : IsIso (e.hom ≫ morphismRestrict (π K v) U.val) := he.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_left e.hom _

end EPIPaperISexticProj.E0AlgebraicSpecialization
