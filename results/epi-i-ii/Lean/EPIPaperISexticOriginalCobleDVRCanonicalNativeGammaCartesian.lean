import EPIPaperISexticOriginalCobleDVRCanonicalNativeChartReduction
import EPIPaperISexticOriginalCobleActualGammaCanonicalAQuotientBridge

/-! Scheme-theoretic original Γ_A pullback inside the actual moving
conductor-index Rees chart. Both the closed and open arrows are original. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open AlgebraicGeometry.Scheme.IdealSheafData
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open EPIOneMarkedRees HomogeneousLocalization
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

variable (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K v))
variable (ht : (ρ K) t.val = s.val)
variable (hn : originalCobleAffineNormalizationFromPlane K s.val ≠ 0)
variable (hp : (J₀ K).map (originalCobleAffineNormalizationFromPlane K) =
  Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K s.val)))

abbrev originalCobleDVRCanonicalNativeGammaCoeff : B K v t →+* SrcA K :=
  (originalCobleConductorReesChartRingHom K s hn hp).comp
    (originalCobleDVRCanonicalNativeChartReduction K v s t ht)

theorem originalCobleDVRCanonicalNativeGamma_cartesian :
    IsPullback (Spec.map (CommRingCat.ofHom (originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp)))
      (originalCobleGammaConormalAChart K) (j K v t)
      (originalCobleDVRSecondCenterInclusion K v) := by
  let α := CommRingCat.ofHom (originalCobleDVRCanonicalNativeChartReduction K v s t ht)
  let β := CommRingCat.ofHom (originalCobleConductorReesChartRingHom K s hn hp)
  let h₀ := originalCobleActualGammaCanonicalA_native_carte K s hn hp
  let h₁ := originalCobleDVRCanonicalNativeChartReduction_cartesian K v s t ht
  have hc : Spec.map (α ≫ β) = Spec.map β ≫ Spec.map α := Spec.map_comp α β
  change IsPullback (Spec.map (α ≫ β)) (originalCobleGammaConormalAChart K) (j K v t)
    (originalCobleActualStrictTransformInclusion K ≫ originalCobleDVROldToFirst K v)
  exact (congrArg (fun f => IsPullback f (originalCobleGammaConormalAChart K) (j K v t)
    (originalCobleActualStrictTransformInclusion K ≫ originalCobleDVROldToFirst K v)) hc).mpr
      (h₀.paste_horiz h₁)

theorem originalCobleDVRCanonicalNativeGamma_ideal :
    let T := Spec (CommRingCat.of (B K v t))
    let U : T.affineOpens := ⟨⊤,isAffineOpen_top T⟩
    ((originalCobleDVRSecondCenter K v).comap (j K v t)).ideal U =
      (RingHom.ker (originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp)).map
        (Scheme.ΓSpecIso (CommRingCat.of (B K v t))).inv.hom := by
  let T := Spec (CommRingCat.of (B K v t))
  let U : T.affineOpens := ⟨⊤,isAffineOpen_top T⟩
  let e := j K v t
  let i := originalCobleDVRSecondCenterInclusion K v
  let a := originalCobleGammaConormalAChart K
  let ψ := CommRingCat.ofHom (originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp)
  let _ : IsOpenImmersion e := recoveredCobleDVRNativeSelectedChart_openImmersion K v (d K v t)
    (originalCobleDVRSelectedReesDenominator_degree K v t (1 : Plane K))
  let _ : IsClosedImmersion i := originalCobleDVRSecondCenter_isClosedImmersion K v
  have hi : i.ker = originalCobleDVRSecondCenter K v := rfl
  have hh : (i.ker.comap e).ideal U = (Spec.map ψ).ker.ideal U :=
    (ideal_comap_of_isOpenImmersion i.ker e U).trans
      (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion i (Spec.map ψ) a e
        (originalCobleDVRCanonicalNativeGamma_cartesian K v s t ht hn hp) U).symm
  exact (congrArg (fun J => (J.comap e).ideal U) hi).symm.trans
    (hh.trans (Scheme.Hom.ker_Spec_map_ideal_top ψ))

end EPIPaperISexticProj.E0AlgebraicSpecialization
