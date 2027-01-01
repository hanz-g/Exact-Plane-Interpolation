import EPIPaperISexticOriginalCobleDVRCanonicalEulerActualPairOnCut
import EPIPaperISexticOriginalCobleDVRCanonicalFiniteEulerPairLocalization
import EPIPaperISexticOriginalCobleDVRCanonicalFiniteEulerUnitCutRegular

/-! Both normalized Euler frames give genuine Rees indices for the
same second center over the whole original Γ_A. All generators are
transported through the actual sections isomorphism of the unit cut. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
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
private abbrev τ (t : actualReesIndex (J K v)) :=
  originalCobleDVRReesAwayCoeff K v (d K v t) (MvPolynomial.C (PowerSeries.X : PowerSeries K))

theorem originalCobleDVRCanonicalFiniteEuler_actual_second_pair_indices
    (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K v)) (ht : (ρ K) t.val=s.val)
    (hn : originalCobleAffineNormalizationFromPlane K s.val ≠ 0)
    (hp : (J₀ K).map (originalCobleAffineNormalizationFromPlane K) =
      Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K s.val)))
    (g α b y : B K v t)
    (hI : (originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp).ker =
      Ideal.span (insert (τ K v t) (Set.singleton g)))
    (hg : ∀ z : B K v t, g*z ∈ Ideal.span (Set.singleton (τ K v t)) →
      z ∈ Ideal.span (Set.singleton (τ K v t)))
    (hα : originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp α =
      (originalCobleCoframeFormFiniteA K)^6)
    (hy : originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp y = aChartT K) :
    let f := α*y
    let U := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K v t f
    let e := (originalCobleDVRCanonicalNativeGammaUnitSections K v t f).hom.hom
    let l : B K v t →+* Localization.Away f := algebraMap (B K v t) (Localization.Away f)
    let G := l (α*g+b*(τ K v t))
    let Ginf := (l y)^4*G+(l y)^2*l (τ K v t)
    IsUnit (originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp f) ∧
    ∃ r₀ rInf : OriginalCobleDVRSecondCentralPairIndex K v,
      ∃ h₀ : r₀.U = U, ∃ hInf : rInf.U = U,
        (cast (congrArg (fun V : (originalCobleDVRFirstGlued K v).affineOpens => (Γ(originalCobleDVRFirstGlued K v,V.val) : Type u)) h₀) r₀.tg.val) = e G ∧ (cast (congrArg (fun V : (originalCobleDVRFirstGlued K v).affineOpens => (Γ(originalCobleDVRFirstGlued K v,V.val) : Type u)) hInf) rInf.tg.val) = e Ginf := by
  let f : B K v t := α*y
  let S := Localization.Away f
  let l : B K v t →+* S := algebraMap (B K v t) S
  let A₀ : S := l (τ K v t)
  let G : S := l (α*g+b*(τ K v t))
  let Ginf : S := (l y)^4*G+(l y)^2*A₀
  obtain ⟨hf,hL,hR⟩ := originalCobleDVRCanonicalFiniteEulerPair_localized_actual_center K v
    s t ht hn hp g α b y hI hα hy
  obtain ⟨hG,hAG,hGi,hAGi⟩ := originalCobleDVRCanonicalFiniteEulerUnitCut_regular K v
    s t ht hn hp g α b y hg hf
  obtain ⟨r₀,h₀,hg₀⟩ :=
    originalCobleDVRCanonicalEulerUnitCut_actual_pair K v s t ht hn hp f hf G hL hG hAG
  obtain ⟨rInf,hInf,hgInf⟩ :=
    originalCobleDVRCanonicalEulerUnitCut_actual_pair K v s t ht hn hp f hf Ginf hR hGi hAGi
  exact ⟨hf,r₀,rInf,h₀,hInf,hg₀,hgInf⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
