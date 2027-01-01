import EPIPaperISexticOriginalCobleDVRSecondGlobalExceptionalOverGamma
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! The actual global second Rees central fibre is the pullback over the original old first
fibre, hence over the actual coefficient closed point. Its exceptional component maps into it
over actual Γ. This does not assert a union with an old strict component. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev π := originalCobleDVRSecondGlobalProjection K v
private abbrev j := originalCobleDVROldToFirst K v
private abbrev p := originalCobleDVRFirstCoefficientProjection K v
private abbrev a := originalCobleActualStrictTransformInclusion K
private abbrev ρ := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries K →+* K))

abbrev OriginalCobleDVRSecondCentralFibre := pullback (π K v) (j K v)

abbrev originalCobleDVRSecondCentralToGlobal :
    OriginalCobleDVRSecondCentralFibre K v ⟶ OriginalCobleDVRSecondGlobalRees K v :=
  pullback.fst (π K v) (j K v)

abbrev originalCobleDVRSecondCentralToOld :
    OriginalCobleDVRSecondCentralFibre K v ⟶ OriginalCobleGluedOldArm K :=
  pullback.snd (π K v) (j K v)

theorem originalCobleDVRSecondCentralOverOld_cartesian :
    IsPullback (originalCobleDVRSecondCentralToGlobal K v)
      (originalCobleDVRSecondCentralToOld K v) (π K v) (j K v) :=
  IsPullback.of_hasPullback _ _

theorem originalCobleDVRSecondCentralCoefficient_cartesian :
    IsPullback (originalCobleDVRSecondCentralToGlobal K v)
      (originalCobleDVRSecondCentralToOld K v ≫ originalCobleDVROldCoefficientProjection K)
      (π K v ≫ p K v) (ρ K) :=
  (originalCobleDVRSecondCentralOverOld_cartesian K v).paste_vert
    (originalCobleDVRFirst_closed_fibre K v)

abbrev originalCobleDVRSecondCentralCoefficientIso :
    OriginalCobleDVRSecondCentralFibre K v ≅ pullback (π K v ≫ p K v) (ρ K) :=
  (originalCobleDVRSecondCentralCoefficient_cartesian K v).isoPullback

theorem originalCobleDVRSecondCentral_kernel_is_tau :
    (originalCobleDVRSecondCentralToGlobal K v).ker =
      (Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span (Set.singleton (PowerSeries.X : PowerSeries K))).map
          (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries K))).inv.hom)).comap (π K v ≫ p K v) := by
  let _ : IsClosedImmersion (j K v) := originalCobleDVROldToFirst_isClosedImmersion K v
  let I := Scheme.IdealSheafData.ofIdealTop
    ((Ideal.span (Set.singleton (PowerSeries.X : PowerSeries K))).map
      (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries K))).inv.hom)
  have h : (j K v).ker = I.comap (p K v) := originalCobleDVROldFibre_ker_is_tau_pullback K v
  exact (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion (j K v) (π K v)).trans
    ((congrArg (fun D : (originalCobleDVRFirstGlued K v).IdealSheafData => D.comap (π K v)) h).trans
      (Scheme.IdealSheafData.comap_comp I (π K v) (p K v)).symm)

private theorem original_coble_global_central_W_outer :
    IsPullback (originalCobleDVRSecondGlobalWToSecond K v)
      (originalCobleDVRSecondGlobalWToGamma K v) (π K v) (a K ≫ j K v) :=
  IsPullback.of_hasPullback (π K v) (originalCobleDVRSecondCenterInclusion K v)

def originalCobleDVRSecondGlobalWToCentral :
    OriginalCobleDVRSecondGlobalExceptionalOverGamma K v ⟶
      OriginalCobleDVRSecondCentralFibre K v :=
  (originalCobleDVRSecondCentralOverOld_cartesian K v).lift
    (originalCobleDVRSecondGlobalWToSecond K v)
    (originalCobleDVRSecondGlobalWToGamma K v ≫ a K)
    ((original_coble_global_central_W_outer K v).w.trans (Category.assoc _ _ _).symm)

theorem originalCobleDVRSecondGlobalWToCentral_over_ambient :
    originalCobleDVRSecondGlobalWToCentral K v ≫ originalCobleDVRSecondCentralToGlobal K v =
      originalCobleDVRSecondGlobalWToSecond K v :=
  (originalCobleDVRSecondCentralOverOld_cartesian K v).lift_fst _ _ _

theorem originalCobleDVRSecondGlobalWToCentral_over_Gamma_cartesian :
    IsPullback (originalCobleDVRSecondGlobalWToCentral K v)
      (originalCobleDVRSecondGlobalWToGamma K v)
      (originalCobleDVRSecondCentralToOld K v) (a K) :=
  (original_coble_global_central_W_outer K v).of_right'
    (originalCobleDVRSecondCentralOverOld_cartesian K v)

theorem originalCobleDVRSecondGlobalWToCentral_isClosedImmersion :
    IsClosedImmersion (originalCobleDVRSecondGlobalWToCentral K v) := by
  let _ : IsClosedImmersion (a K) := inferInstance
  exact MorphismProperty.of_isPullback
    (originalCobleDVRSecondGlobalWToCentral_over_Gamma_cartesian K v).flip
    (inferInstance : IsClosedImmersion (a K))

end EPIPaperISexticProj.E0AlgebraicSpecialization
