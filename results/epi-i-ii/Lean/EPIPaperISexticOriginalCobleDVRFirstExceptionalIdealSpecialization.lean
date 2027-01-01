import EPIPaperISexticOriginalCobleDVROldFibreCharts
import EPIPaperISexticOriginalCobleExceptionalOffCenter
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! The genuine projective marked center specializes to the same old
ten-center ideal (not merely to the same support). Thus the marked
exceptional image ideal specializes to the original old one. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open EPIPaperI.ActualPlaneChartZero.NativeScheme (originalPlane affinePlane parameterization)
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open TwoOpenBase A743
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalX₀CoverParameterization_openImmersion
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private theorem oldCenter_affine_read :
    (originalCobleOldCenterIdeal K).comap (parameterization K) =
      ofIdealTop ((OriginalCobleOldCoordinateCenter K).map
        (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv.hom) := by
  let S := affinePlane K
  let I := (originalCobleOldCenterIdeal K).comap (parameterization K)
  let J := OriginalCobleOldCoordinateCenter K
  let e := Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))
  let p := I.ideal ⟨⊤, isAffineOpen_top S⟩
  let f := e.inv.hom
  have hc : p.comap f = J :=
    originalTen_centerIdeal_X₀_eq_A743 (originalCobleOldRosterA K) (originalCobleOldRosterB K)
      (originalCobleOldCenterIdeal K) rfl
  have hf : Function.Surjective f := (ConcreteCategory.bijective_of_isIso e.inv).2
  have hp : J.map f = p :=
    (congrArg (Ideal.map f) hc).symm.trans (Ideal.map_comap_of_surjective f hf p)
  exact ((equivOfIsAffine (X := S)).symm_apply_apply I).symm.trans
    (congrArg (fun D : Ideal Γ(S, (⊤ : S.Opens)) => (ofIdealTop D : S.IdealSheafData)) hp.symm)

private theorem projective_center_on_special_affine :
    ((originalCobleDVRProjectiveCenter K v).comap (originalCobleDVRPlaneCut K)).comap
        (parameterization K) =
      (originalCobleOldCenterIdeal K).comap (parameterization K) := by
  let R := CommRingCat.of (Plane K)
  let S := CommRingCat.of (Poly₂ K)
  let c : R ⟶ S := CommRingCat.ofHom
    (MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K)))
  let J := center (originalCobleDVRMarkedArc K v)
  let I := originalCobleDVRProjectiveCenter K v
  let a := parameterization K
  let b := originalCobleDVRPlaneParameterization K
  let ρ := originalCobleDVRPlaneCut K
  have hJ : J.map c.hom = OriginalCobleOldCoordinateCenter K := by
    change J.map (MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))) =
      OriginalCobleOldCoordinateCenter K
    simpa only [pow_one] using originalCobleDVRMarkedCenter_pow_specializes K v 1
  have hπ : a ≫ ρ = Spec.map c ≫ b :=
    originalCobleDVRPlaneCut_native_X₀_arrow K
  have h : I.comap b = ofIdealTop (J.map (Scheme.ΓSpecIso R).inv.hom) :=
    originalCobleDVRProjectiveCenter_X₀_sheaf K v
  calc
    (I.comap ρ).comap a = I.comap (a ≫ ρ) := (comap_comp I a ρ).symm
    _ = I.comap (Spec.map c ≫ b) := congrArg (fun f => I.comap f) hπ
    _ = (I.comap b).comap (Spec.map c) := comap_comp I (Spec.map c) b
    _ = (ofIdealTop (J.map (Scheme.ΓSpecIso R).inv.hom)).comap (Spec.map c) :=
      congrArg (fun D => D.comap (Spec.map c)) h
    _ = ofIdealTop ((J.map c.hom).map (Scheme.ΓSpecIso S).inv.hom) :=
      comap_ofIdealTop_map_ΓSpecIso_inv c J
    _ = (originalCobleOldCenterIdeal K).comap a :=
      (congrArg (fun H : Ideal (Poly₂ K) => ofIdealTop
        (H.map (Scheme.ΓSpecIso S).inv.hom)) hJ).trans (oldCenter_affine_read K).symm

private theorem ideal_comap_support_complement_is_top {X : Scheme.{u}} (I : X.IdealSheafData)
    (V : X.Opens) (h : I.support.compl = V) : I.comap V.ι = ⊤ := by
  apply (comap_eq_top_iff I V.ι).mpr
  rw [h]
  apply top_unique
  intro x _
  exact (Scheme.Hom.mem_preimage V.ι).mpr x.property

/-- Identifies the actual scheme-theoretic center after specialization
on the same original projective plane, with its original labels. -/
theorem originalCobleDVRProjectiveCenter_specializes_as_ideal :
    (originalCobleDVRProjectiveCenter K v).comap (originalCobleDVRPlaneCut K) =
      originalCobleOldCenterIdeal K := by
  let I := (originalCobleDVRProjectiveCenter K v).comap (originalCobleDVRPlaneCut K)
  let J := originalCobleOldCenterIdeal K
  let V : (originalPlane K).Opens := centerComplement J
  let Z : Bool → Scheme.{u} := fun k => Bool.rec (affinePlane K) V.toScheme k
  let e : ∀ k, Z k ⟶ originalPlane K := fun k =>
    Bool.rec (motive := fun j => Z j ⟶ originalPlane K) (parameterization K) V.ι k
  let _ : ∀ k, IsOpenImmersion (e k) := fun
    | false => inferInstanceAs (IsOpenImmersion (parameterization K))
    | true => inferInstanceAs (IsOpenImmersion V.ι)
  have hV : I.support.compl = V :=
    (compl_support_comap _ _).trans (originalCobleDVRPlaneCut_preimage_nativeRight K v)
  have hTwo : V.ι.opensRange ⊔ (parameterization K).opensRange = ⊤ :=
    (sup_comm _ _).trans (originalTwoBaseArms_cover (originalCobleOldRosterA K)
      (originalCobleOldRosterB K) J rfl)
  have hCover : (⨆ k, (e k).opensRange) = ⊤ :=
    iSup_bool_eq.trans hTwo
  apply ext_of_comap_iSup_opensRange_eq_top e hCover
  intro k
  cases k
  · exact projective_center_on_special_affine K v
  · exact (ideal_comap_support_complement_is_top I V hV).trans
      (ideal_comap_support_complement_is_top J V rfl).symm

/-- The inverse image of the actual relative projective center by the
same original first Rees projection. -/
abbrev originalCobleDVRFirstMarkedExceptionalIdeal :
    (originalCobleDVRFirstGlued K v).IdealSheafData :=
  (originalCobleDVRProjectiveCenter K v).comap (originalCobleDVRFirstProjection K v)

theorem originalCobleDVRFirstMarkedExceptionalIdeal_specializes :
    (originalCobleDVRFirstMarkedExceptionalIdeal K v).comap (originalCobleDVROldToFirst K v) =
      originalCobleOldExceptionalIdeal K := by
  let I := originalCobleDVRProjectiveCenter K v
  let f := originalCobleDVROldToFirst K v
  let g := originalCobleDVRFirstProjection K v
  let p := originalCobleGluedOldProjection K
  let c := originalCobleDVRPlaneCut K
  calc
    (I.comap g).comap f = I.comap (f ≫ g) := (comap_comp I f g).symm
    _ = I.comap (p ≫ c) := congrArg (fun a => I.comap a) (originalCobleDVROldToFirst_over_plane K v)
    _ = (I.comap c).comap p := comap_comp I p c
    _ = originalCobleOldExceptionalIdeal K :=
      congrArg (fun H => H.comap p) (originalCobleDVRProjectiveCenter_specializes_as_ideal K v)

end EPIPaperISexticProj.E0AlgebraicSpecialization
