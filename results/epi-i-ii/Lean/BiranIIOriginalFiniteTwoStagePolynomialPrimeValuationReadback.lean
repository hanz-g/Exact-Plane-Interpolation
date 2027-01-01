import BiranIIOriginalFiniteTwoStageRationalFunctionField
import EPINativeAffineChartFractionCoordinates
import EPINativeAffinePrimePolynomialValuation
import EPINativeBlowupOffCentrePrimeValuation
import BiranIIOriginalFiniteSecondMarkedSmoothGeometry
import EPIPaperIOriginalLabelledPointDisjointness

/-! On the same literal original twice marked plane, the actual
fraction-field coordinate isomorphism can be chosen so that an
irreducible polynomial has a genuine codimension-one prime with
its exact principal-prime valuation (every nondivisible polynomial
has order zero). Both actual blowups preserve the valuation because
their centers are finite rational marks of smooth surfaces. -/
namespace BiranII.OriginalFiniteTwoStagePolynomialPrimeValuationReadback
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
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w
variable {k : Type u} [Field k] [CharZero k] {ι : Type v} [Fintype ι]
  {ρ : Type w} [Fintype ρ]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_twice_marked_polynomial_prime_valuation_readback
    (p : ι → k × k) (hp : Function.Injective p)
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 _)
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k))) :
    let P := originalPlane k
    let Y := (originalFiniteProjectiveCenter p).blowup
    let J : Y.IdealSheafData := ⨅ b, (q b).ker
    let X := J.blowup
    let g := J.blowupToBase ≫ (originalFiniteProjectiveCenter p).blowupToBase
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
                X.ord (e.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) a)) z = 0)) := by
  intro P Y J X g overP overX hOpen properX noethX
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  let _ : IsProper (J.blowupToBase ≫ originalGlobalFirstGround p) := properX
  let _ : IsLocallyNoetherian X := noethX
  let I := originalFiniteProjectiveCenter p
  let β := I.blowupToBase
  let γ := J.blowupToBase
  let π := Proj.toSpecCoeff (grade k)
  let _ : P.Over (Spec (CommRingCat.of k)) := overP
  let _ : IsOpenImmersion (parameterization k) := hOpen
  obtain ⟨hP,hX,hDom,e,hRead⟩ := actual_original_twice_marked_rational_function_field p hp q hq hDistinct
  let _ : IsIntegral P := hP
  let _ : IsIntegral X := hX
  let _ : IsDominant (γ ≫ β) := hDom
  let _ : IsProper π := original_projective_plane_to_coefficient_isProper k
  let _ : IsSeparated π := inferInstance
  let _ : SmoothOfRelativeDimension 2 π := smooth_space k 2
  let _ : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian π
  let _ : IsDominant (parameterization k) := inferInstance
  let geomY := actual_original_finite_first_geometry p hp
  let _ : IsIntegral Y := geomY.1
  let _ : IsProper (originalGlobalFirstGround p) := geomY.2.1
  let _ : IsSeparated (originalGlobalFirstGround p) := inferInstance
  let _ : SmoothOfRelativeDimension 2 (originalGlobalFirstGround p) := geomY.2.2
  let _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (originalGlobalFirstGround p)
  refine ⟨hP,hX,hDom,e,hRead,?_⟩
  intro f hf
  obtain ⟨η,hIdeal,hη,hηOther⟩ := actual_affine_prime_factor_valuation f hf
  obtain ⟨y,hYProj,hYord⟩ := actual_native_affine_chart_fraction_coordinate_order (parameterization k)
    originalParameterization_overCoefficients η
  let m (i : ι) := originalPointX₀ (p i).1 (p i).2
  have hm (i : ι) : m i ≫ π = 𝟙 _ := originalPointX₀_over_coefficients (p i).1 (p i).2
  have hmd : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)) := by
    intro i j h
    exact hp (original_point_eq_forces_coordinates (p i).1 (p i).2 (p j).1 (p j).2
      (⊥ : PrimeSpectrum k) (⊥ : PrimeSpectrum k) h)
  have hyOff : (y : P) ∉ I.support :=
    actual_native_marked_codim_one_off_support π m hm hmd y
  obtain ⟨_,hβ,z,hβProj,hβord⟩ := actual_native_blowup_off_centre_prime_valuation I y hyOff
  let _ : IsDominant β := hβ
  have hzOff : (z : Y) ∉ J.support :=
    actual_native_marked_codim_one_off_support (originalGlobalFirstGround p) q hq hDistinct z
  obtain ⟨_,hγ,w,hγProj,hγord⟩ := actual_native_blowup_off_centre_prime_valuation J z hzOff
  let _ : IsDominant γ := hγ
  let eP := (parameterization k).functionFieldAlgEquivOfIsOpenImmersion
    originalParameterization_overCoefficients (FractionRing (Poly₂ k))
  have hSame (a : Poly₂ k) :
      e.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) a) =
        γ.functionFieldMap (β.functionFieldMap
          (eP.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) a))) := by
    apply e.injective
    let u := eP.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) a)
    have hcomp : (γ ≫ β).functionFieldMap u = γ.functionFieldMap (β.functionFieldMap u) :=
      ConcreteCategory.congr_hom (Scheme.Hom.functionFieldMap_comp γ β) u
    calc
      _ = algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) a := e.apply_symm_apply _
      _ = eP u := (eP.apply_symm_apply _).symm
      _ = e ((γ ≫ β).functionFieldMap u) := (hRead u).symm
      _ = _ := congrArg e hcomp
  have hOrder (a : Poly₂ k) :
      X.ord (e.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) a)) w =
      (Spec (CommRingCat.of (Poly₂ k))).ord
        (algebraMap (Poly₂ k) (Spec (CommRingCat.of (Poly₂ k))).functionField a) η := by
    let u := eP.symm (algebraMap (Poly₂ k) (FractionRing (Poly₂ k)) a)
    calc
      _ = X.ord (γ.functionFieldMap (β.functionFieldMap u)) w :=
        congrArg (fun a : X.functionField => X.ord a w) (hSame a)
      _ = Y.ord (β.functionFieldMap u) z := hγord _
      _ = P.ord u y := hβord _
      _ = _ := hYord a
  have hwOff : γ (w : X) ∉ J.support := hγProj.symm ▸ hzOff
  have hG : g (w : X) = (y : P) := by
    change β (γ (w : X)) = _
    exact (congrArg β hγProj).trans hβProj
  have hwOldOff : g (w : X) ∉ I.support := hG.symm ▸ hyOff
  exact ⟨η,w,hIdeal,hwOff,hwOldOff,hG.trans hYProj,
    (hOrder f).trans hη,fun a ha => (hOrder a).trans (hηOther a ha)⟩

end
end BiranII.OriginalFiniteTwoStagePolynomialPrimeValuationReadback
