import EPIPaperISexticOriginalCobleDVRActualGammaAWholeEulerCochain

/-! Canonical choice on the whole original Γ_A from the actual
conductor lift. The finite Euler coframe is then an unconditional
existence theorem on this exact chosen arc and chart. -/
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
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev J := center (originalCobleDVRMarkedArc K (v K))
private abbrev J₀ := OriginalCobleOldCoordinateCenter K
private abbrev ρ := MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
private abbrev P := originalCobleCoframePolyFiniteA K

structure OriginalCobleActualGammaAFiniteEulerChart where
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

theorem originalCobleActualGammaAFiniteEulerChart_nonempty :
    Nonempty (OriginalCobleActualGammaAFiniteEulerChart K) := by
  obtain ⟨s,t,hP,hn,hp,ht,_,hR⟩ :=
    originalCobleDVRActualGammaA_entire_canonical_moving_conductor_chart K (v K)
  exact ⟨⟨s,t,hP,hn,hp,ht,hR⟩⟩

def originalCobleActualGammaAFiniteEulerChart : OriginalCobleActualGammaAFiniteEulerChart K :=
  Classical.choice (originalCobleActualGammaAFiniteEulerChart_nonempty K)

abbrev originalCobleActualGammaAFiniteEulerRing (C : OriginalCobleActualGammaAFiniteEulerChart K) :=
  Away (reesAlgebra.grade (J K)) (originalCobleDVRSelectedReesDenominator K (v K) C.t (1 : Plane K))
abbrev originalCobleActualGammaAFiniteEulerCoeff (C : OriginalCobleActualGammaAFiniteEulerChart K) :
    originalCobleActualGammaAFiniteEulerRing K C →+* SrcA K :=
  originalCobleDVRCanonicalNativeGammaCoeff K (v K) C.s C.t C.ht C.hn C.hp
private abbrev β (C : OriginalCobleActualGammaAFiniteEulerChart K) :=
  originalCobleDVRReesAwayCoeff K (v K) (originalCobleDVRSelectedReesDenominator K (v K) C.t (1 : Plane K))
private abbrev τ (C : OriginalCobleActualGammaAFiniteEulerChart K) := β K C (MvPolynomial.C (PowerSeries.X : PowerSeries K))
private abbrev u (C : OriginalCobleActualGammaAFiniteEulerChart K) := β K C C.t.val
private abbrev F (C : OriginalCobleActualGammaAFiniteEulerChart K) :=
  β K C ((MvPolynomial.map (σ := Fin 2) (PowerSeries.C : K →+* PowerSeries K)) (literalOriginalY0Equation K))

theorem originalCobleActualGammaA_chosen_finite_Euler_frame :
    let C := originalCobleActualGammaAFiniteEulerChart K
    let ψ := originalCobleActualGammaAFiniteEulerCoeff K C
    ∃ g H α b : originalCobleActualGammaAFiniteEulerRing K C,
      RingHom.ker ψ = Ideal.span (insert (τ K C) (Set.singleton g)) ∧
      (∀ x : originalCobleActualGammaAFiniteEulerRing K C,
        g*x ∈ Ideal.span (Set.singleton (τ K C)) → x ∈ Ideal.span (Set.singleton (τ K C))) ∧
      F K C-(u K C)^2*g = τ K C*H ∧ ψ (u K C) = P K ∧
      ψ α = (originalCobleCoframeFormFiniteA K)^6 ∧
      let G := α*g+b*(τ K C)
      let R := α*H-(u K C)^2*b
      G ∈ RingHom.ker ψ ∧
      α*(F K C)-(u K C)^2*G = τ K C*R ∧
      literalRatPointSource K (ψ R) =
        (literalRatPointSource K (P K))^2*originalCobleActualEulerThreePoleRational K := by
  let C := originalCobleActualGammaAFiniteEulerChart K
  exact originalCobleDVRActualGammaA_native_finite_Euler_frame K C.s C.t C.ht C.hP C.hn C.hp C.hRange

end EPIPaperISexticProj.E0AlgebraicSpecialization
