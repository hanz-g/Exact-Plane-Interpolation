import BiranIIOriginalFiniteTwoStagePolynomialPrimeValuationReadback
import EPINativeBlowupOffCentreValuationExhaustion
import EPINativeAffinePrimeValuationExhaustion
import EPINativeAffineChartFractionCoordinates

/-! Complete affine prime exhaustion on the original twice-marked
surface, with ONE actual e retained for all directions. The
forward primes and exact chart readback are the previously
verified simultaneous witness. Conversely any actual codimension-
one point outside the two original pulled center supports and
the complement of the actual original X₀ chart comes from a
height-one affine polynomial prime, with exact orders on the
same given point. -/
namespace BiranII.OriginalFiniteTwoStagePolynomialPrimeExhaustion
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
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w
variable {k : Type u} [Field k] [CharZero k] {ι : Type v} [Fintype ι]
  {ρ : Type w} [Fintype ρ]
attribute [local instance] MvPolynomial.gradedAlgebra


theorem actual_original_twice_marked_polynomial_prime_exhaustion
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
              g (z : X) ∉ (originalFiniteProjectiveCenter p).support ∧
              g (z : X) = parameterization k (η : Spec (CommRingCat.of (Poly₂ k))) ∧
              X.ord (e.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) f)) z = 1 ∧
              (∀ a : Poly₂ k, ¬ f ∣ a →
                X.ord (e.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) a)) z = 0)) ∧
          (∀ z : CodimensionOnePoint X,
            J.blowupToBase (z : X) ∉ J.support →
            g (z : X) ∉ I.support →
            g (z : X) ∈ Set.range (parameterization k) →
            ∃ (η : CodimensionOnePoint (Spec (CommRingCat.of (Poly₂ k)))) (f : Poly₂ k),
              Irreducible f ∧
              (show PrimeSpectrum (Poly₂ k) from
                (η : Spec (CommRingCat.of (Poly₂ k)))).asIdeal = Ideal.span {f} ∧
              g (z : X) = parameterization k (η : Spec (CommRingCat.of (Poly₂ k))) ∧
              X.ord (e.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) f)) z = 1 ∧
              (∀ a : Poly₂ k, ¬ f ∣ a →
                X.ord (e.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) a)) z = 0)) := by
  intro P I Y J X g overP overX hOpen properX noethX
  let _ : P.Over (Spec (CommRingCat.of k)) := overP
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  let _ : IsOpenImmersion (parameterization k) := hOpen
  let _ : IsProper (J.blowupToBase ≫ originalGlobalFirstGround p) := properX
  let _ : IsLocallyNoetherian X := noethX
  obtain ⟨hP,hX,hDom,e,hRead,hForward⟩ :=
    actual_original_twice_marked_polynomial_prime_valuation_readback p hp q hq hDistinct
  let _ : IsIntegral P := hP
  let _ : IsIntegral X := hX
  let _ : IsDominant g := hDom
  let β := I.blowupToBase
  let γ := J.blowupToBase
  let π := Proj.toSpecCoeff (grade k)
  let _ : IsProper π := original_projective_plane_to_coefficient_isProper k
  let _ : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian π
  let _ : IsDominant (parameterization k) := inferInstance
  let geomY := actual_original_finite_first_geometry p hp
  let _ : IsIntegral Y := geomY.1
  let _ : IsProper (originalGlobalFirstGround p) := geomY.2.1
  let _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (originalGlobalFirstGround p)
  refine ⟨hP,hX,hDom,e,hRead,hForward,?_⟩
  intro z hz₂ hz₁ hz₀
  obtain ⟨_,hγ,u,hu,hγord⟩ := actual_native_blowup_off_centre_valuation_exhaustion J z hz₂
  let _ : IsDominant γ := hγ
  have huOff : β (u : Y) ∉ I.support := by
    intro h
    apply hz₁
    exact (congrArg β hu) ▸ h
  obtain ⟨_,hβ,y,hy,hβord⟩ := actual_native_blowup_off_centre_valuation_exhaustion I u huOff
  let _ : IsDominant β := hβ
  have hyz : (y : P) = g (z : X) := hy.trans (congrArg β hu)
  have hyChart : (y : P) ∈ Set.range (parameterization k) := hyz.symm ▸ hz₀
  obtain ⟨η,hη⟩ := (CodimensionOnePoint.mem_range_mapOfIsOpenImmersion (parameterization k)).mpr hyChart
  have hηy : parameterization k (η : Spec (CommRingCat.of (Poly₂ k))) = (y : P) :=
    congrArg Subtype.val hη
  obtain ⟨f,hf,hIdeal,hηOrd,hηOther⟩ := actual_native_affine_prime_valuation_exhaustion η
  let eP := (parameterization k).functionFieldAlgEquivOfIsOpenImmersion
    originalParameterization_overCoefficients (FractionRing (Poly₂ k))
  have hSame (a : Poly₂ k) :
      e.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) a) =
        γ.functionFieldMap (β.functionFieldMap
          (eP.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) a))) := by
    apply e.injective
    let v := eP.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) a)
    have hcomp : g.functionFieldMap v = γ.functionFieldMap (β.functionFieldMap v) :=
      ConcreteCategory.congr_hom (Scheme.Hom.functionFieldMap_comp γ β) v
    calc
      _ = algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) a := e.apply_symm_apply _
      _ = eP v := (eP.apply_symm_apply _).symm
      _ = e (g.functionFieldMap v) := (hRead v).symm
      _ = _ := congrArg e hcomp
  have hOrder (a : Poly₂ k) :
      X.ord (e.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) a)) z =
      (Spec (CommRingCat.of (Poly₂ k))).ord
        (algebraMap (Poly₂ k) (Spec (CommRingCat.of (Poly₂ k))).functionField a) η := by
    let v := eP.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) a)
    calc
      _ = X.ord (γ.functionFieldMap (β.functionFieldMap v)) z :=
        congrArg (fun b : X.functionField => X.ord b z) (hSame a)
      _ = Y.ord (β.functionFieldMap v) u := hγord _
      _ = P.ord v y := hβord _
      _ = P.ord v (parameterization k (η : Spec (CommRingCat.of (Poly₂ k)))) :=
        congrArg (P.ord v) hηy.symm
      _ = (Spec (CommRingCat.of (Poly₂ k))).ord ((parameterization k).functionFieldMap v) η :=
        (TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap (parameterization k) v η).symm
      _ = _ := congrArg (fun b : (Spec (CommRingCat.of (Poly₂ k))).functionField =>
        (Spec (CommRingCat.of (Poly₂ k))).ord b η)
          (actual_native_affine_chart_fraction_coordinate_pullback (parameterization k)
            originalParameterization_overCoefficients a)
  exact ⟨η,f,hf,hIdeal,hyz.symm.trans hηy.symm,
    (hOrder f).trans hηOrd,fun a ha => (hOrder a).trans (hηOther a ha)⟩

end
end BiranII.OriginalFiniteTwoStagePolynomialPrimeExhaustion
