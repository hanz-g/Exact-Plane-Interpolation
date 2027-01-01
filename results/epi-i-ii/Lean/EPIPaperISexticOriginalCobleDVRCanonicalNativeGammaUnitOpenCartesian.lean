import EPIPaperISexticOriginalCobleDVRCanonicalNativeGammaCartesian

/-! A unit of the genuine Γ_A quotient cuts out an actual affine
subopen of the same moving canonical Rees chart without removing any
point of Γ_A. The proof is schematic, not merely an equality of ranges. -/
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
private abbrev B (t : actualReesIndex (J K v)) := Away (reesAlgebra.grade (J K v)) (d K v t)
private abbrev j (t : actualReesIndex (J K v)) :=
  recoveredCobleDVRNativeSelectedChart K v (d K v t)
    (originalCobleDVRSelectedReesDenominator_degree K v t (1 : Plane K))

private theorem sameGammaAway_cartesian {R L : CommRingCat.{u}} (q : R ⟶ L) (f : R)
    (hf : IsUnit (q f)) :
    let z := CommRingCat.ofHom (IsLocalization.Away.lift (S := Localization.Away f) (g := q.hom) f hf)
    let e := CommRingCat.ofHom (algebraMap R (Localization.Away f))
    IsPullback (Spec.map z) (𝟙 (Spec L)) (Spec.map e) (Spec.map q) := by
  let z := CommRingCat.ofHom (IsLocalization.Away.lift (S := Localization.Away f) (g := q.hom) f hf)
  let e := CommRingCat.ofHom (algebraMap R (Localization.Away f))
  let _ : IsOpenImmersion (Spec.map e) := Scheme.isOpenImmersion_SpecMap_localizationAway f
  have hRing : e ≫ z = q := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (IsLocalization.Away.lift_eq
      (S := Localization.Away f) (g := q.hom) f hf)
  apply IsPullback.of_vert_isIso_mono
  constructor
  exact (Spec.map_comp e z).symm.trans
    ((congrArg Spec.map hRing).trans (Category.id_comp (Spec.map q)).symm)

theorem originalCobleDVRCanonicalNativeGamma_after_unit_open_cartesian
    (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K v)) (ht : (ρ K) t.val=s.val)
    (hn : originalCobleAffineNormalizationFromPlane K s.val ≠ 0)
    (hp : (J₀ K).map (originalCobleAffineNormalizationFromPlane K) =
      Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K s.val)))
    (f : B K v t) (hf : IsUnit (originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp f)) :
    let q := originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp
    let z := CommRingCat.ofHom (IsLocalization.Away.lift (S := Localization.Away f) (g := q) f hf)
    let e := Spec.map (CommRingCat.ofHom (algebraMap (B K v t) (Localization.Away f)))
    IsPullback (Spec.map z) (originalCobleGammaConormalAChart K) (e ≫ j K v t)
      (originalCobleDVRSecondCenterInclusion K v) := by
  let q := originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp
  let h := originalCobleDVRCanonicalNativeGamma_cartesian K v s t ht hn hp
  have ha := sameGammaAway_cartesian (CommRingCat.ofHom q) f hf
  simpa only [Category.id_comp] using ha.paste_vert h

end EPIPaperISexticProj.E0AlgebraicSpecialization
