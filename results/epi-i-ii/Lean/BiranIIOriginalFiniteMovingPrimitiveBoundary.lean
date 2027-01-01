import BiranIIOriginalFiniteTwoStagePolynomialPrimeExhaustion
import BiranIIOriginalFiniteSecondMarkedFactorialDimension
import EPINativeMovingPrimitiveCoordinateNormalization

/-! The actual original two-stage moving Weil divisor has a
complete primitive polynomial basis in the ONE original affine
coordinate readback from the located two-way prime exhaustion.
The same common scale makes every coefficient off the original
boundary vanish. Original factoriality and properness are derived
from the original smooth marked model, not passed as assumptions. -/
namespace BiranII.OriginalFiniteMovingPrimitiveBoundary
open AlgebraicGeometry CategoryTheory TopologicalSpace Order Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry SchemeWeilDivisor
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open EPIPaperI.OriginalX0MarkedPointNativeReadback EPIPaperI.OriginalLabelledPointDisjointness
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalFiniteTwoStageEulerGeometry BiranII.OriginalFiniteSecondMarkedSmoothGeometry
open BiranII.OriginalFiniteSecondMarkedFactorialDimension
open BiranII.OriginalFiniteTwoStageRationalFunctionField BiranII.NativeStandardProjectivePlaneIntegral
open BiranII.JointOrdinary
open EPIPaperI.CriticalOriginalProjectivePlaneProper EPI.Incidence.Coble.ProperBridge
open BiranII.OriginalFiniteTwoStagePolynomialPrimeExhaustion
open EPI.NativeMovingCartierPrimeAvoidance EPI.NativeCartierRationalSectionBasis
open EPI.NativeMovingPrimitiveCoordinateNormalization
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w
variable {k : Type u} [Field k] [CharZero k] {ι : Type v} [Fintype ι]
  {ρ : Type w} [Fintype ρ]
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] IsNormalScheme.of_uniqueFactorizationMonoid_stalk

theorem actual_original_finite_moving_primitive_boundary
    (p : ι → k × k) (hp : Function.Injective p)
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 _)
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k))) :
    let P := originalPlane k
    let I := originalFiniteProjectiveCenter p
    let Y := I.blowup
    let J : Y.IdealSheafData := ⨅ b, (q b).ker
    let X := J.blowup
    let g := J.blowupToBase ≫ I.blowupToBase
    let π := J.blowupToBase ≫ originalGlobalFirstGround p
    let _ : P.Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (grade k)⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : IsOpenImmersion (parameterization k) := originalX₀CoverParameterization_openImmersion
    let _ : IsIntegral X := (actual_original_finite_second_marked_smooth_geometry p hp q hq hDistinct).1
    let _ : IsProper π := (actual_original_finite_second_marked_smooth_geometry p hp q hq hDistinct).2.1
    let _ : IsNoetherian X := isNoetherian_of_finiteType π
    let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) :=
      (actual_original_finite_second_marked_factorial_dimension p hp q hq hDistinct).1
    let _ : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, by simp⟩⟩
    ∀ (D : SchemeWeilDivisor X)
      (_hMove : ∀ y : CodimensionOnePoint X, ∃ a : Additive X.functionFieldˣ,
        0 ≤ D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor a ∧
        (D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor a) y = 0)
      (m : ℕ) (_hDim : Module.finrank k Γ((actualMovingLine D).obj,⊤) = m+1),
      let C := equivCartierDivisorOfUniqueFactorizationMonoid D
      ∃ hP : IsIntegral P,
        let _ : IsIntegral P := hP
        ∃ hDom : IsDominant g,
          let _ : IsDominant g := hDom
          ∃ (e : X.functionField ≃ₐ[k] FractionRing (Poly₂ k))
            (b : Module.Basis (Fin (m+1)) k Γ(C.sheaf,⊤))
            (scale : X.functionFieldˣ) (c : Fin (m+1) → Poly₂ k),
            (∀ a : P.functionField, e (g.functionFieldMap a) =
              (parameterization k).functionFieldAlgEquivOfIsOpenImmersion
                originalParameterization_overCoefficients (FractionRing (Poly₂ k)) a) ∧
            (∀ f : Poly₂ k, Irreducible f →
              ∃ (η : CodimensionOnePoint (Spec (CommRingCat.of (Poly₂ k))))
                  (z : CodimensionOnePoint X),
                (show PrimeSpectrum (Poly₂ k) from
                  (η : Spec (CommRingCat.of (Poly₂ k)))).asIdeal = Ideal.span {f} ∧
                J.blowupToBase (z : X) ∉ J.support ∧
                g (z : X) ∉ I.support ∧
                g (z : X) = parameterization k (η : Spec (CommRingCat.of (Poly₂ k))) ∧
                X.ord (e.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) f)) z = 1 ∧
                (∀ a : Poly₂ k, ¬ f ∣ a →
                  X.ord (e.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) a)) z = 0)) ∧
            LinearIndependent k c ∧
            (∀ f : Poly₂ k, (∀ i, f ∣ c i) → IsUnit f) ∧
            (∀ i, (scale : X.functionField) * nativeCartierRationalRead k C (b i) =
              e.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) (c i))) ∧
            (∀ z : CodimensionOnePoint X,
              J.blowupToBase (z : X) ∉ J.support →
              g (z : X) ∉ I.support →
              g (z : X) ∈ Set.range (parameterization k) →
              (D - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor
                (Additive.ofMul scale)) z = 0) := by
  intro P I Y J X g π overP overX hOpen hInt hProper hNoeth hFact hNonempty D hMove m hDim C
  let _ : P.Over (Spec (CommRingCat.of k)) := overP
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  let _ : IsOpenImmersion (parameterization k) := hOpen
  let _ : IsIntegral X := hInt
  let _ : IsProper (X ↘ Spec (CommRingCat.of k)) := (show IsProper π from hProper)
  let _ : IsNoetherian X := hNoeth
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
  let _ : Nonempty (⊤ : X.Opens) := hNonempty
  obtain ⟨hP,_,hDom,e,hRead,hForward,hReverse⟩ :=
    actual_original_twice_marked_polynomial_prime_exhaustion p hp q hq hDistinct
  let _ : IsIntegral P := hP
  let _ : IsDominant g := hDom
  have hPrime (f : Poly₂ k) (hf : Irreducible f) :
      ∃ z : CodimensionOnePoint X,
        X.ord (e.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) f)) z = 1 ∧
        (∀ a : Poly₂ k, ¬ f ∣ a →
          X.ord (e.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) a)) z = 0) := by
    obtain ⟨_,z,_,_,_,_,hz,hOther⟩ := hForward f hf
    exact ⟨z,hz,hOther⟩
  obtain ⟨b,scale,c,hInd,hPrim,hNativeRead,hCancel,_⟩ :=
    actual_native_fixed_free_primitive_polynomial_basis k D hMove e hPrime hDim
  refine ⟨hP,hDom,e,b,scale,c,hRead,hForward,hInd,hPrim,hNativeRead,?_⟩
  intro z hz₂ hz₁ hz₀
  obtain ⟨_,f,hf,_,_,hz,hOther⟩ := hReverse z hz₂ hz₁ hz₀
  exact hCancel z f hf hz hOther

end
end BiranII.OriginalFiniteMovingPrimitiveBoundary
