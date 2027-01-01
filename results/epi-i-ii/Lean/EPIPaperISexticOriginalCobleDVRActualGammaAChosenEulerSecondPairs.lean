import EPIPaperISexticOriginalCobleDVRActualGammaAChosenEulerFrame
import EPIPaperISexticOriginalCobleDVRCanonicalFiniteEulerActualSecondPair
import EPIPaperISexticOriginalCobleDVRCanonicalNativeGammaUnitAffineGammaIso

/-! The chosen Euler-corrected finite and reciprocal native indices
live on one actual first-family open containing the *whole* original
Γ_A, with its exact affine closed-centre quotient. This does not
extend the chart to either of the binary axes. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open BiranII EPIOneMarkedRees HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev A (U : (Y K).affineOpens) := Γ(Y K,U.val)
private abbrev C := originalCobleActualGammaAFiniteEulerChart K
private abbrev B := originalCobleActualGammaAFiniteEulerRing K (C K)
private abbrev ψ := originalCobleActualGammaAFiniteEulerCoeff K (C K)
private abbrev d := originalCobleDVRSelectedReesDenominator K (v K) (C K).t (1 : Plane K)
private abbrev τ := originalCobleDVRReesAwayCoeff K (v K) (d K)
  (MvPolynomial.C (PowerSeries.X : PowerSeries K))


private abbrev u₀ := originalCobleDVRReesAwayCoeff K (v K) (d K) (C K).t.val
private abbrev F₀ := originalCobleDVRReesAwayCoeff K (v K) (d K)
  ((MvPolynomial.map (σ := Fin 2) (PowerSeries.C : K →+* PowerSeries K)) (literalOriginalY0Equation K))

/-- One actual frame retains the residual and the same native lifted y. -/
structure OriginalCobleDVRActualGammaAEulerFrameData where
  g : B K
  H : B K
  α : B K
  b : B K
  y : B K
  kernel : (ψ K).ker = Ideal.span (insert (τ K) (Set.singleton g))
  regular : ∀ z : B K, g*z ∈ Ideal.span (Set.singleton (τ K)) → z ∈ Ideal.span (Set.singleton (τ K))
  residual : F₀ K-(u₀ K)^2*g=τ K*H
  radius : ψ K (u₀ K)=originalCobleCoframePolyFiniteA K
  alpha : ψ K α=(originalCobleCoframeFormFiniteA K)^6
  param : ψ K y=aChartT K
  corrected_mem : α*g+b*τ K ∈ (ψ K).ker
  corrected_residual : α*F₀ K-(u₀ K)^2*(α*g+b*τ K)=τ K*(α*H-(u₀ K)^2*b)
  rational : literalRatPointSource K (ψ K (α*H-(u₀ K)^2*b)) =
    (literalRatPointSource K (originalCobleCoframePolyFiniteA K))^2*originalCobleActualEulerThreePoleRational K

theorem originalCobleDVRActualGammaAEulerFrameData_nonempty :
    Nonempty (OriginalCobleDVRActualGammaAEulerFrameData K) := by
  let C₀ := C K
  have hs : Function.Surjective (ψ K) :=
    (originalCobleConductorReesChartRingHom_surjective K C₀.s C₀.hn C₀.hp).comp
      (originalCobleDVRCanonicalNativeChartReduction_surj K (v K) C₀.s C₀.t C₀.ht)
  obtain ⟨g,H,α,b,hI,hReg,hF,hu,hα,hMem,hE,hR⟩ :=
    originalCobleActualGammaA_chosen_finite_Euler_frame K
  obtain ⟨y,hy⟩ := hs (aChartT K)
  exact ⟨⟨g,H,α,b,y,hI,hReg,hF,hu,hα,hy,hMem,hE,hR⟩⟩

def originalCobleDVRActualGammaAEulerFrameData : OriginalCobleDVRActualGammaAEulerFrameData K :=
  Classical.choice (originalCobleDVRActualGammaAEulerFrameData_nonempty K)

theorem originalCobleDVRActualGammaA_Euler_second_pairs_for_frame
    (D : OriginalCobleDVRActualGammaAEulerFrameData K) :
    let g := D.g
    let α := D.α
    let b := D.b
    let y := D.y
    let f := α*y
    let U := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K (v K) (C K).t f
    let l : B K →+* Localization.Away f := algebraMap (B K) (Localization.Away f)
    let E := (originalCobleDVRCanonicalNativeGammaUnitSections K (v K) (C K).t f).hom.hom
    let G := l (α*g + b*τ K)
    ∃ r₀ rInf : OriginalCobleDVRSecondCentralPairIndex K (v K),
      ∃ h₀ : r₀.U=U, ∃ hInf : rInf.U=U,
        cast (congrArg (fun U : (Y K).affineOpens => (A K U : Type u)) h₀) r₀.tg.val = E G ∧
        cast (congrArg (fun U : (Y K).affineOpens => (A K U : Type u)) hInf) rInf.tg.val = E ((l y)^4*G+(l y)^2*l (τ K)) ∧
        ∃ e : Spec (CommRingCat.of (SrcA K)) ≅ Spec
            (CommRingCat.of (OriginalCobleDVRSecondCentreAffineRing K (v K) U)),
          e.hom ≫ originalCobleDVRSecondCenterAffineChart K (v K) U =
            originalCobleGammaConormalAChart K := by

  let C₀ := C K
  obtain ⟨hf,r₀,rInf,h₀,hInf,h₀',hInf'⟩ :=
    originalCobleDVRCanonicalFiniteEuler_actual_second_pair_indices K (v K) C₀.s C₀.t
      C₀.ht C₀.hn C₀.hp D.g D.α D.b D.y D.kernel D.regular D.alpha D.param
  obtain ⟨e,he⟩ := originalCobleDVRCanonicalNativeGammaUnitAffineChart_over_original_GammaA K (v K)
    C₀.s C₀.t C₀.ht C₀.hn C₀.hp (D.α*D.y) hf
  exact ⟨r₀,rInf,h₀,hInf,h₀',hInf',e,he⟩

theorem originalCobleDVRActualGammaA_chosen_Euler_second_pairs_over_same_original_GammaA :
    ∃ g α b y : B K,
      ψ K α = (originalCobleCoframeFormFiniteA K)^6 ∧ ψ K y = aChartT K ∧
      let f := α*y
      let U := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K (v K) (C K).t f
      let l : B K →+* Localization.Away f := algebraMap (B K) (Localization.Away f)
      let E := (originalCobleDVRCanonicalNativeGammaUnitSections K (v K) (C K).t f).hom.hom
      let G := l (α*g + b*τ K)
      ∃ r₀ rInf : OriginalCobleDVRSecondCentralPairIndex K (v K),
        ∃ h₀ : r₀.U=U, ∃ hInf : rInf.U=U,
          cast (congrArg (fun U : (Y K).affineOpens => (A K U : Type u)) h₀) r₀.tg.val = E G ∧
          cast (congrArg (fun U : (Y K).affineOpens => (A K U : Type u)) hInf) rInf.tg.val = E ((l y)^4*G+(l y)^2*l (τ K)) ∧
          ∃ e : Spec (CommRingCat.of (SrcA K)) ≅ Spec
              (CommRingCat.of (OriginalCobleDVRSecondCentreAffineRing K (v K) U)),
            e.hom ≫ originalCobleDVRSecondCenterAffineChart K (v K) U =
              originalCobleGammaConormalAChart K := by
  let D := originalCobleDVRActualGammaAEulerFrameData K
  obtain ⟨r₀,rInf,h₀,hInf,h₀',hInf',e,he⟩ :=
    originalCobleDVRActualGammaA_Euler_second_pairs_for_frame K D
  exact ⟨D.g,D.α,D.b,D.y,D.alpha,D.param,r₀,rInf,h₀,hInf,h₀',hInf',e,he⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
