import EPIPaperISexticOriginalCobleDVRActualGammaALocalNativeBranchCorrection
import EPIPaperISexticOriginalCobleDVRGammaAConductorShiftedCommonAffine
import EPIPaperISexticOriginalCobleDVRCanonicalNativeGammaFiniteCorrectedGenerator

/-! A single prescribed moving arc realizes the same correction on all
twenty named branches of the original canonical chart; the physically
shared affine refinements and the conductor complement produce one
actual section of Γ_A. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open EPIOneMarkedRees HomogeneousLocalization
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalCobleGammaConormalAChart_isOpenImmersion
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- This is the very moving arc for which the three-pole corrections
were obtained on the twenty genuine original branch charts. -/
def originalCobleDVRActualEulerCechArc : Fin 10 → K × K :=
  Classical.choose (originalCobleDVRActualGammaA_same_arc_correction_in_shifted_chart K)

private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev J := center (originalCobleDVRMarkedArc K (v K))
private abbrev J₀ := OriginalCobleOldCoordinateCenter K
private abbrev ρ := MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
private abbrev U (t : actualReesIndex (J K)) := originalCobleDVRSelectedGluedAffineOpen K (v K) t 1
private abbrev d (t : actualReesIndex (J K)) := originalCobleDVRSelectedReesDenominator K (v K) t 1
private abbrev B (t : actualReesIndex (J K)) := Away (reesAlgebra.grade (J K)) (d K t)
private abbrev β (t : actualReesIndex (J K)) := originalCobleDVRReesAwayCoeff K (v K) (d K t)
private abbrev F (t : actualReesIndex (J K)) :=
  β K t ((MvPolynomial.map (σ := Fin 2) (PowerSeries.C : K →+* PowerSeries K))
    (literalOriginalY0Equation K))
private abbrev u (t : actualReesIndex (J K)) := β K t t.val
private abbrev τ (t : actualReesIndex (J K)) := β K t (MvPolynomial.C (PowerSeries.X : PowerSeries K))
private abbrev P := originalCobleCoframePolyFiniteA K
private abbrev A := (originalCobleCoframeFormFiniteA K)^6
private abbrev η := literalRatPointSource K
private abbrev L := CommRingCat.of (RatFunc K)
private abbrev D (e : SrcA K) : (Spec (CommRingCat.of (SrcA K))).Opens := PrimeSpectrum.basicOpen e
private abbrev read (e : SrcA K) (he : e ≠ 0) (z : Γ((D K e).toScheme,⊤)) :=
  (Scheme.ΓSpecIso (L K)).hom ((originalCobleActualGammaA_principal_generic K e he).appTop z)
private abbrev Γchart := originalCobleGammaConormalAChart K
private abbrev ι := originalCobleDVRSecondCenterInclusion K (v K)

theorem originalCobleDVRActualGammaA_whole_finite_Euler_correction
    (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K)) (ht : (ρ K) t.val = s.val)
    (hP₀ : originalCobleAffineNormalizationFromPlane K s.val = P K)
    (hn : originalCobleAffineNormalizationFromPlane K s.val ≠ 0)
    (hp : (J₀ K).map (originalCobleAffineNormalizationFromPlane K) =
      Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K s.val)))
    (hO : (ι K) ⁻¹ᵁ (U K t).val = (Γchart K).opensRange)
    (g H : B K t) (hF : F K t-(u K t)^2*g = τ K t*H)
    (hU : originalCobleDVRCanonicalNativeGammaCoeff K (v K) s t ht hn hp (u K t) = P K) :
    ∃ a : SrcA K, η K a = originalCobleActualGammaA_finite_correction_value K
      (A K * originalCobleDVRCanonicalNativeGammaCoeff K (v K) s t ht hn hp H) := by
  have hP : P K ≠ 0 := fun h => hn (hP₀.trans h)
  apply originalCobleActualGammaA_finite_correction_of_named_branches K _ hP
  intro j
  rcases j with ⟨b,k⟩
  let i := originalCobleFinTenOrder.symm k
  have hi : originalCobleFinTenOrder i = k := Equiv.apply_symm_apply _ _
  let j₀ : ActualE0BranchIndex := (b,originalCobleFinTenOrder i)
  let p := originalCobleActualABranchPrime K j₀
  obtain ⟨c,e,he,_,hpe,hE,z,hz⟩ :=
    (Classical.choose_spec (originalCobleDVRActualGammaA_same_arc_correction_in_shifted_chart K)) i b
  obtain ⟨V,f,hf,h₀,h₁,hpf,hD,z',hz'⟩ :=
    originalCobleDVR_conductor_and_shifted_common_affine K (v K) t hO i c p e he hpe hE z
  have hRead : read K f hf z' = originalCobleDVRActualNormalizedDirectionalRational K (v K) i -
      originalCobleActualEulerThreePoleRational K :=
    (congrArg (Scheme.ΓSpecIso (L K)).hom hz').trans hz
  have hPrime : p = originalCobleActualABranchPrime K (b,k) :=
    congrArg (fun z => originalCobleActualABranchPrime K (b,z)) hi
  obtain ⟨a,ha⟩ := originalCobleDVRActualGammaA_native_local_branch_correction K (v K) s t ht hn hp
    g H hF hU hP i c V h₀ h₁ f hf p hpf hD z' hRead
  exact ⟨f,hf,(congrArg (fun x : PrimeSpectrum (SrcA K) => x ∈ D K f) hPrime).mp hpf,a,ha⟩

theorem originalCobleDVRActualGammaA_native_finite_Euler_frame
    (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K)) (ht : (ρ K) t.val = s.val)
    (hP₀ : originalCobleAffineNormalizationFromPlane K s.val = P K)
    (hn : originalCobleAffineNormalizationFromPlane K s.val ≠ 0)
    (hp : (J₀ K).map (originalCobleAffineNormalizationFromPlane K) =
      Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K s.val)))
    (hO : (ι K) ⁻¹ᵁ (U K t).val = (Γchart K).opensRange) :
    let ψ := originalCobleDVRCanonicalNativeGammaCoeff K (v K) s t ht hn hp
    ∃ g H α b : B K t,
      RingHom.ker ψ = Ideal.span (insert (τ K t) (Set.singleton g)) ∧
      (∀ x : B K t, g*x ∈ Ideal.span (Set.singleton (τ K t)) →
        x ∈ Ideal.span (Set.singleton (τ K t))) ∧
      F K t-(u K t)^2*g = τ K t*H ∧ ψ (u K t) = P K ∧
      ψ α = A K ∧
      let G := α*g+b*(τ K t)
      let J := α*H-(u K t)^2*b
      G ∈ RingHom.ker ψ ∧
      α*(F K t)-(u K t)^2*G = τ K t*J ∧
      η K (ψ J) = (η K (P K))^2*originalCobleActualEulerThreePoleRational K := by
  obtain ⟨g,H,hI,hReg,hF,hU⟩ :=
    originalCobleDVRCanonicalNativeGamma_residual_and_regular_pair K (v K) s t ht hn hp
  have hU' := hU.trans hP₀
  obtain ⟨a,ha⟩ := originalCobleDVRActualGammaA_whole_finite_Euler_correction K s t ht hP₀ hn hp
    hO g H hF hU'
  have hP : P K ≠ 0 := fun h => hn (hP₀.trans h)
  obtain ⟨α,b,hα,_,hG,hEq,hR⟩ :=
    originalCobleDVRCanonicalNativeGamma_finite_corrected_generator K (v K) s t ht hn hp
      g H a hI hF hU' hP ha
  exact ⟨g,H,α,b,hI,hReg,hF,hU',hα,hG,hEq,hR⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
