import EPIPaperISexticOriginalCobleDVRActualGammaAWholeTranslatedEulerCochain

/-! The fixed whole physical conductor chart and its corrected
finite Euler frame for the actual translated shift-one arc.
The chart is chosen from the same generic original moving
conductor theorem, not imported from the unshifted family. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open BiranII EPIOneMarkedRees HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalCobleGammaConormalAChart_isOpenImmersion
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualTranslatedEulerCechArc K (1 : K)
private abbrev J := center (originalCobleDVRMarkedArc K (v K))
private abbrev J₀ := OriginalCobleOldCoordinateCenter K
private abbrev ρ := MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
private abbrev P := originalCobleCoframePolyFiniteA K

structure OriginalCobleActualGammaATranslatedFiniteEulerChart where
  s : actualReesIndex (J₀ K)
  t : actualReesIndex (J K)
  hP : originalCobleAffineNormalizationFromPlane K s.val = P K
  hn : originalCobleAffineNormalizationFromPlane K s.val ≠ 0
  hp : (J₀ K).map (originalCobleAffineNormalizationFromPlane K) =
    Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K s.val))
  ht : (ρ K) t.val = s.val
  hRange : (originalCobleDVRSecondCenterInclusion K (v K)) ⁻¹ᵁ
    (originalCobleDVRSelectedGluedAffineOpen K (v K) t (1 : Plane K)).val =
      (originalCobleGammaConormalAChart K).opensRange

theorem originalCobleActualGammaATranslatedFiniteEulerChart_nonempty :
    Nonempty (OriginalCobleActualGammaATranslatedFiniteEulerChart K) := by
  obtain ⟨s,t,hP,hn,hp,ht,_,hR⟩ :=
    originalCobleDVRActualGammaA_entire_canonical_moving_conductor_chart K (v K)
  exact ⟨⟨s,t,hP,hn,hp,ht,hR⟩⟩

def originalCobleActualGammaATranslatedFiniteEulerChart : OriginalCobleActualGammaATranslatedFiniteEulerChart K :=
  Classical.choice (originalCobleActualGammaATranslatedFiniteEulerChart_nonempty K)

abbrev originalCobleActualGammaATranslatedFiniteEulerRing (C : OriginalCobleActualGammaATranslatedFiniteEulerChart K) :=
  Away (reesAlgebra.grade (J K)) (originalCobleDVRSelectedReesDenominator K (v K) C.t (1 : Plane K))
abbrev originalCobleActualGammaATranslatedFiniteEulerCoeff (C : OriginalCobleActualGammaATranslatedFiniteEulerChart K) :
    originalCobleActualGammaATranslatedFiniteEulerRing K C →+* SrcA K :=
  originalCobleDVRCanonicalNativeGammaCoeff K (v K) C.s C.t C.ht C.hn C.hp
private abbrev β (C : OriginalCobleActualGammaATranslatedFiniteEulerChart K) :=
  originalCobleDVRReesAwayCoeff K (v K) (originalCobleDVRSelectedReesDenominator K (v K) C.t (1 : Plane K))
private abbrev τ (C : OriginalCobleActualGammaATranslatedFiniteEulerChart K) := β K C (MvPolynomial.C (PowerSeries.X : PowerSeries K))
private abbrev u (C : OriginalCobleActualGammaATranslatedFiniteEulerChart K) := β K C C.t.val
private abbrev F (C : OriginalCobleActualGammaATranslatedFiniteEulerChart K) :=
  β K C ((MvPolynomial.map (σ := Fin 2) (PowerSeries.C : K →+* PowerSeries K)) (literalOriginalY0Equation K))

theorem originalCobleActualGammaA_chosen_translated_finite_Euler_frame :
    let C := originalCobleActualGammaATranslatedFiniteEulerChart K
    let ψ := originalCobleActualGammaATranslatedFiniteEulerCoeff K C
    ∃ g H α b : originalCobleActualGammaATranslatedFiniteEulerRing K C,
      RingHom.ker ψ = Ideal.span (insert (τ K C) (Set.singleton g)) ∧
      (∀ x : originalCobleActualGammaATranslatedFiniteEulerRing K C,
        g*x ∈ Ideal.span (Set.singleton (τ K C)) → x ∈ Ideal.span (Set.singleton (τ K C))) ∧
      F K C-(u K C)^2*g = τ K C*H ∧ ψ (u K C) = P K ∧
      ψ α = (originalCobleCoframeFormFiniteA K)^6 ∧
      let G := α*g+b*(τ K C)
      let R := α*H-(u K C)^2*b
      G ∈ RingHom.ker ψ ∧
      α*(F K C)-(u K C)^2*G = τ K C*R ∧
      literalRatPointSource K (ψ R) =
        (literalRatPointSource K (P K))^2*originalCobleActualTranslatedEulerThreePoleRational K (1 : K) := by
  let C := originalCobleActualGammaATranslatedFiniteEulerChart K
  exact originalCobleDVRActualGammaA_native_translated_finite_Euler_frame K C.s C.t C.ht C.hP C.hn C.hp C.hRange

end EPIPaperISexticProj.E0AlgebraicSpecialization
