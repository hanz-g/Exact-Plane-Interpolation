import EPIPaperISexticOriginalCobleDVRCanonicalEulerUnitCutSectionsArrow
import EPIPaperISexticOriginalCobleDVRCanonicalNativeGammaResidual
import EPIPaperICobleNativeTransportedKerQuotient
import EPIPaperISexticOriginalCobleDVRCanonicalNativeGammaUnitAffineGammaIso

/-! The same actual canonical Gamma_A comparison is a *specified*
coefficient isomorphism, reading the native ψ, not simply an arbitrary
open-immersion isomorphism with the same range. All later finite/
reciprocal affine coefficient restrictions use this native map. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open EPIPaperI.CobleSecondBlowupChart
open BiranII EPIOneMarkedRees HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev J₀ := OriginalCobleOldCoordinateCenter K
private abbrev ρ := MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
private abbrev d (t : actualReesIndex (J K v)) := originalCobleDVRSelectedReesDenominator K v t 1
private abbrev B (t : actualReesIndex (J K v)) := Away (reesAlgebra.grade (J K v)) (d K v t)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev i := originalCobleDVRSecondCenterInclusion K v
private abbrev j := originalCobleGammaConormalAChart K

theorem originalCobleDVRCanonicalEulerUnitCut_original_GammaA_coefficient_iso
    (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K v))
    (ht : (ρ K) t.val=s.val) (hn : originalCobleAffineNormalizationFromPlane K s.val≠0)
    (hp : (J₀ K).map (originalCobleAffineNormalizationFromPlane K) =
      Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K s.val)))
    (f : B K v t)
    (hf : IsUnit (originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp f)) :
    let U := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K v t f
    let I := (originalCobleDVRSecondCenter K v).ideal U
    let E := originalCobleDVRCanonicalNativeGammaUnitSections K v t f
    let ψ := originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp
    let q := IsLocalization.Away.lift (S := Localization.Away f) (g := ψ) f hf
    ∃ e : (Γ(Y K v,U.val) ⧸ I) ≃+* SrcA K,
      (∀ a : Localization.Away f, e (Ideal.Quotient.mk I (E.hom a))=q a) ∧
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ originalCobleDVRSecondCenterAffineChart K v U = j K := by
  let U := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K v t f
  let I := (originalCobleDVRSecondCenter K v).ideal U
  let E := originalCobleDVRCanonicalNativeGammaUnitSections K v t f
  let e₀ := E.commRingCatIsoToRingEquiv
  let ψ := originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp
  let R := Localization.Away f
  let q : R →+* SrcA K := IsLocalization.Away.lift (S := R) (g := ψ) f hf
  let γ := CommRingCat.ofHom q
  have hψ : Function.Surjective ψ :=
    (originalCobleConductorReesChartRingHom_surjective K s hn hp).comp
      (originalCobleDVRCanonicalNativeChartReduction_surj K v s t ht)
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨a,ha⟩ := hψ z
    exact ⟨algebraMap (B K v t) R a,
      (IsLocalization.Away.lift_eq (S := R) (g := ψ) f hf a).trans ha⟩
  have hI : I=q.ker.map e₀.toRingHom :=
    originalCobleDVRCanonicalNativeGammaUnitOpen_center_exact K v s t ht hn hp f hf
  obtain ⟨e,he⟩ := native_transported_kernel_quotient_equiv e₀ q hq I hI
  let ε := CommRingCat.ofHom e.toRingHom
  let m := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have hm : m ≫ ε = E.inv ≫ γ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change e (Ideal.Quotient.mk I a)=q (e₀.symm a)
    exact (congrArg (fun x => e (Ideal.Quotient.mk I x)) (e₀.apply_symm_apply a)).symm.trans (he (e₀.symm a))
  refine ⟨e,he,?_⟩
  let k := originalCobleDVRCanonicalNativeGammaUnitOpenArrow K v t f
  let j₀ := originalCobleDVRSecondCenterAffineChart K v U
  let _ : IsClosedImmersion (i K v) := originalCobleDVRSecondCenter_isClosedImmersion K v
  apply (cancel_mono (i K v)).mp
  calc
    _ = Spec.map ε ≫ j₀ ≫ i K v := Category.assoc _ _ _
    _ = Spec.map ε ≫ Spec.map m ≫ U.property.fromSpec :=
      congrArg (fun z => Spec.map ε ≫ z) (originalCobleDVRSecondCenterAffineChart_over_first K v U)
    _ = (Spec.map ε ≫ Spec.map m) ≫ U.property.fromSpec := (Category.assoc _ _ _).symm
    _ = Spec.map (E.inv ≫ γ) ≫ U.property.fromSpec :=
      congrArg (fun z => z ≫ U.property.fromSpec) ((Spec.map_comp m ε).symm.trans (congrArg Spec.map hm))
    _ = (Spec.map γ ≫ Spec.map E.inv) ≫ U.property.fromSpec :=
      congrArg (fun z => z ≫ U.property.fromSpec) (Spec.map_comp E.inv γ)
    _ = Spec.map γ ≫ k := (Category.assoc _ _ _).trans
      (congrArg (fun z => Spec.map γ ≫ z) (originalCobleDVRCanonicalNativeGammaUnitSections_over_first K v t f))
    _ = _ := (originalCobleDVRCanonicalNativeGamma_after_unit_open_cartesian K v s t ht hn hp f hf).w

end EPIPaperISexticProj.E0AlgebraicSpecialization
