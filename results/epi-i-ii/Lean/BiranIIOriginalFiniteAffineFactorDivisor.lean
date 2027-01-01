import BiranIIOriginalFiniteTwoStagePolynomialPrimeExhaustion
import EPINativeTwiceBlowupAffinePrimeUniqueness

/-! In the SAME original affine function-field coordinates, the
principal divisor of an irreducible polynomial has one actual
prime of coefficient one on the original open complement of the
two marked centres and infinity, and no other prime there.
Both directions of the original located exhaustion and the actual
off-centre uniqueness are used; the original e and its readback
are retained. This is the off-boundary divisor input for each
absolute factor after scalar extension. -/
namespace BiranII.OriginalFiniteAffineFactorDivisor
open AlgebraicGeometry CategoryTheory TopologicalSpace Order Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open EPIPaperI.OriginalX0MarkedPointNativeReadback EPIPaperI.OriginalLabelledPointDisjointness
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalFiniteTwoStageEulerGeometry BiranII.OriginalFiniteSecondMarkedSmoothGeometry
open BiranII.OriginalFiniteTwoStageRationalFunctionField BiranII.NativeStandardProjectivePlaneIntegral
open BiranII.JointOrdinary
open EPIPaperI.CriticalOriginalProjectivePlaneProper EPI.Incidence.Coble.ProperBridge
open EPI.NativeAffineChartFractionCoordinates EPI.NativeAffinePrimePolynomialValuation
open EPI.NativeBlowupOffCentrePrimeValuation
open EPI.NativeBlowupOffCentreValuationExhaustion EPI.NativeAffinePrimeValuationExhaustion
open BiranII.OriginalFiniteTwoStagePolynomialPrimeValuationReadback
open BiranII.OriginalFiniteTwoStagePolynomialPrimeExhaustion
open EPI.NativeTwiceBlowupAffinePrimeUniqueness
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w
variable {k : Type u} [Field k] [CharZero k] {ι : Type v} [Fintype ι]
  {ρ : Type w} [Fintype ρ]
attribute [local instance] MvPolynomial.gradedAlgebra


theorem actual_original_twice_marked_affine_factor_divisor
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
    let _ : P.Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (grade k)⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨J.blowupToBase ≫ originalGlobalFirstGround p⟩
    let _ : IsOpenImmersion (parameterization k) := originalX₀CoverParameterization_openImmersion
    let _ : IsProper (J.blowupToBase ≫ originalGlobalFirstGround p) :=
      (actual_original_finite_second_marked_smooth_geometry p hp q hq hDistinct).2.1
    let _ : IsLocallyNoetherian X :=
      LocallyOfFiniteType.isLocallyNoetherian (J.blowupToBase ≫ originalGlobalFirstGround p)
    ∃ (hP : IsIntegral P) (hX : IsIntegral X),
      let _ : IsIntegral P := hP
      let _ : IsIntegral X := hX
      ∃ hDom : IsDominant g,
        let _ : IsDominant g := hDom
        ∃ e : X.functionField ≃ₐ[k] FractionRing (Poly₂ k),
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
                X.ord (e.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) a)) z = 0) ∧
              (∀ w : CodimensionOnePoint X,
                J.blowupToBase (w : X) ∉ J.support →
                g (w : X) ∉ I.support →
                g (w : X) ∈ Set.range (parameterization k) →
                w ≠ z →
                X.ord (e.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) f)) w = 0)) := by
  intro P I Y J X g overP overX hOpen hProper hNoeth
  let _ : P.Over (Spec (CommRingCat.of k)) := overP
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  let _ : IsOpenImmersion (parameterization k) := hOpen
  let _ : IsProper (J.blowupToBase ≫ originalGlobalFirstGround p) := hProper
  let _ : IsLocallyNoetherian X := hNoeth
  obtain ⟨hP,hX,hDom,e,hRead,hForward,hReverse⟩ :=
    actual_original_twice_marked_polynomial_prime_exhaustion p hp q hq hDistinct
  let _ : IsIntegral P := hP
  let _ : IsIntegral X := hX
  let _ : IsDominant g := hDom
  refine ⟨hP,hX,hDom,e,hRead,?_⟩
  intro f hf
  obtain ⟨η,z,hη,hz₂,hz₁,hzLoc,hzOrd,hzOther⟩ := hForward f hf
  refine ⟨η,z,hη,hz₂,hz₁,hzLoc,hzOrd,hzOther,?_⟩
  intro w hw₂ hw₁ hw₀ hwNe
  obtain ⟨θ,a,ha,hθ,hwLoc,_,hwOther⟩ := hReverse w hw₂ hw₁ hw₀
  apply hwOther f
  intro hDiv
  have hSpan : Ideal.span ({a} : Set (Poly₂ k)) = Ideal.span {f} :=
    Ideal.span_singleton_eq_span_singleton.mpr (ha.associated_of_dvd hf hDiv)
  have hPrime :
      (show PrimeSpectrum (Poly₂ k) from (θ : Spec (CommRingCat.of (Poly₂ k)))).asIdeal =
      (show PrimeSpectrum (Poly₂ k) from (η : Spec (CommRingCat.of (Poly₂ k)))).asIdeal :=
    hθ.trans (hSpan.trans hη.symm)
  have hSame : (w : X) = (z : X) :=
    actual_native_twice_blowup_affine_prime_lift_unique I J (parameterization k)
      (show PrimeSpectrum (Poly₂ k) from (θ : Spec (CommRingCat.of (Poly₂ k))))
      (show PrimeSpectrum (Poly₂ k) from (η : Spec (CommRingCat.of (Poly₂ k))))
      hPrime (w : X) (z : X) hw₂ hz₂ hw₁ hz₁ hwLoc hzLoc
  exact hwNe (Subtype.ext hSame)

end
end BiranII.OriginalFiniteAffineFactorDivisor
