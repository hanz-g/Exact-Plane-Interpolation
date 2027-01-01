import EPIPaperISexticOriginalCobleDVRCanonicalNativeGammaUnitAffineCenter
import EPIPaperISexticOriginalCobleDVRSecondCenterAffineChart

/-! The actual section-quotient chart of the original second centre,
on the chosen native unit affine, is the same whole Γ_A scheme. This
identifies the maps to the original Γ, not just the coordinate rings. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII EPIOneMarkedRees HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev J₀ := OriginalCobleOldCoordinateCenter K
private abbrev ρ := MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
private abbrev d (t : actualReesIndex (J K v)) :=
  originalCobleDVRSelectedReesDenominator K v t (1 : Plane K)
private abbrev hd (t : actualReesIndex (J K v)) :=
  originalCobleDVRSelectedReesDenominator_degree K v t (1 : Plane K)
private abbrev B (t : actualReesIndex (J K v)) := Away (reesAlgebra.grade (J K v)) (d K v t)
private abbrev C := CommRingCat.of (SrcA K)

theorem originalCobleDVRCanonicalNativeGammaUnitAffineChart_over_original_GammaA
    (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K v)) (ht : (ρ K) t.val=s.val)
    (hn : originalCobleAffineNormalizationFromPlane K s.val ≠ 0)
    (hp : (J₀ K).map (originalCobleAffineNormalizationFromPlane K) =
      Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K s.val)))
    (f : B K v t) (hf : IsUnit (originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp f)) :
    let U := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K v t f
    ∃ e : Spec (C K) ≅ Spec (CommRingCat.of (OriginalCobleDVRSecondCentreAffineRing K v U)),
      e.hom ≫ originalCobleDVRSecondCenterAffineChart K v U = originalCobleGammaConormalAChart K := by
  let U := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K v t f
  let k := originalCobleDVRCanonicalNativeGammaUnitOpenArrow K v t f
  let a := originalCobleGammaConormalAChart K
  let b := originalCobleDVRSecondCenterAffineChart K v U
  let p := originalCobleDVRSecondCenterInclusion K v
  let j := recoveredCobleDVRNativeSelectedChart K v (d K v t) (hd K v t)
  let l := Spec.map (CommRingCat.ofHom (algebraMap (B K v t) (Localization.Away f)))
  let _ : IsOpenImmersion a := originalCobleGammaConormalAChart_isOpenImmersion K
  let _ : IsOpenImmersion b := originalCobleDVRSecondCenterAffineChart_isOpenImmersion K v U
  let _ : IsOpenImmersion j := recoveredCobleDVRNativeSelectedChart_openImmersion K v (d K v t) (hd K v t)
  let _ : IsOpenImmersion l := Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (B K v t)) f
  let _ : IsOpenImmersion k := by change IsOpenImmersion (l ≫ j); infer_instance
  have hPB := originalCobleDVRCanonicalNativeGamma_after_unit_open_cartesian K v s t ht hn hp f hf
  have h₀ : Set.range a.base = p.base ⁻¹' Set.range k.base := by
    simpa only [Set.preimage_univ,Set.image_univ] using
      (Scheme.image_preimage_eq_of_isPullback hPB (Set.univ : Set (Spec (CommRingCat.of (Localization.Away f)))))
  have hU : Set.range k.base = (U.val : Set (originalCobleDVRFirstGlued K v)) := by
    ext x
    have hOpen : k.opensRange = U.val := by
      change k.opensRange = k ''ᵁ (⊤ : (Spec (CommRingCat.of (Localization.Away f))).Opens)
      exact k.image_top_eq_opensRange.symm
    have hr : (k.opensRange : Set (originalCobleDVRFirstGlued K v)) = U.val :=
      congrArg (fun V : (originalCobleDVRFirstGlued K v).Opens =>
        (V : Set (originalCobleDVRFirstGlued K v))) hOpen
    change x ∈ Set.range k.base ↔ x ∈ (U.val : Set _)
    exact (Iff.symm Scheme.Hom.mem_opensRange).trans
      (Iff.of_eq (congrArg (fun V : Set (originalCobleDVRFirstGlued K v) => x ∈ V) hr))
  have hS : Set.range a = Set.range b := by
    exact h₀.trans ((congrArg (fun m => p.base ⁻¹' m) hU).trans
      (originalCobleDVRSecondCenterAffineChart_range K v U).symm)
  exact ⟨IsOpenImmersion.isoOfRangeEq a b hS,IsOpenImmersion.isoOfRangeEq_hom_fac a b hS⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
