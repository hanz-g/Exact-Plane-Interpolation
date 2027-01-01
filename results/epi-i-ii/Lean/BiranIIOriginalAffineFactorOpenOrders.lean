import BiranIIOriginalAffineFactorOpen
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic

/-! The exact native affine prime readbacks of the fixed original
function-field coordinate equivalence, now on the actual nonempty
off-both-centres open. The same literal affine-prime location and
multiplicity-one orders are retained, including all other primes
on this open. The original affine factor provider supplies these
readbacks on the actual marked roster; this proof does not choose
another field equivalence or re-elaborate that large original telescope. -/
namespace BiranII.OriginalAffineFactorOpenOrders
open AlgebraicGeometry CategoryTheory TopologicalSpace Order Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open BiranII.OriginalAffineFactorOpen
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalX₀CoverParameterization_openImmersion
variable (k : Type u) [Field k] (I : (originalPlane k).IdealSheafData) (J : I.blowup.IdealSheafData)
  [IsIntegral J.blowup] [IsLocallyNoetherian J.blowup]
  [J.blowup.Over (Spec (CommRingCat.of k))]
local notation "X" => J.blowup
local notation "g" => (J.blowupToBase ≫ I.blowupToBase)
local notation "U" => originalOffBothCentresAffineOpen k I J
local notation "P₂" => MvPolynomial (Fin 2) k

theorem actual_original_fixed_affine_factor_nonempty_open_orders
    (e : (J.blowup).functionField ≃ₐ[k] FractionRing P₂)
    (hFac : ∀ f : P₂, Irreducible f →
      ∃ (η : CodimensionOnePoint (Spec (CommRingCat.of P₂))) (z : CodimensionOnePoint X),
        (show PrimeSpectrum P₂ from (η : Spec (CommRingCat.of P₂))).asIdeal = Ideal.span {f} ∧
        J.blowupToBase (z : X) ∉ J.support ∧ g (z : X) ∉ I.support ∧
        g (z : X) = parameterization k (η : Spec (CommRingCat.of P₂)) ∧
        (J.blowup).ord (e.symm (algebraMap P₂ (FractionRing P₂) f)) z = 1 ∧
        (∀ a : P₂, ¬ f ∣ a → (J.blowup).ord (e.symm (algebraMap P₂ (FractionRing P₂) a)) z = 0) ∧
        ∀ ζ : CodimensionOnePoint X, J.blowupToBase (ζ : X) ∉ J.support →
          g (ζ : X) ∉ I.support → g (ζ : X) ∈ Set.range (parameterization k) →
          ζ ≠ z → (J.blowup).ord (e.symm (algebraMap P₂ (FractionRing P₂) f)) ζ = 0) :
    Nonempty U ∧
      ∀ f : P₂, Irreducible f →
        ∃ (η : CodimensionOnePoint (Spec (CommRingCat.of P₂))) (z : CodimensionOnePoint X),
          (show PrimeSpectrum P₂ from (η : Spec (CommRingCat.of P₂))).asIdeal = Ideal.span {f} ∧
          (z : X) ∈ U ∧
          g (z : X) = parameterization k (η : Spec (CommRingCat.of P₂)) ∧
          (J.blowup).ord (e.symm (algebraMap P₂ (FractionRing P₂) f)) z = 1 ∧
          (∀ a : P₂, ¬ f ∣ a → (J.blowup).ord (e.symm (algebraMap P₂ (FractionRing P₂) a)) z = 0) ∧
          ∀ ζ : CodimensionOnePoint X, (ζ : X) ∈ U → ζ ≠ z →
            (J.blowup).ord (e.symm (algebraMap P₂ (FractionRing P₂) f)) ζ = 0 := by
  have hU (f : P₂) (hf : Irreducible f) :
      ∃ (η : CodimensionOnePoint (Spec (CommRingCat.of P₂))) (z : CodimensionOnePoint X),
        (show PrimeSpectrum P₂ from (η : Spec (CommRingCat.of P₂))).asIdeal = Ideal.span {f} ∧
        (z : X) ∈ U ∧
        g (z : X) = parameterization k (η : Spec (CommRingCat.of P₂)) ∧
        (J.blowup).ord (e.symm (algebraMap P₂ (FractionRing P₂) f)) z = 1 ∧
        (∀ a : P₂, ¬ f ∣ a → (J.blowup).ord (e.symm (algebraMap P₂ (FractionRing P₂) a)) z = 0) ∧
        ∀ ζ : CodimensionOnePoint X, (ζ : X) ∈ U → ζ ≠ z →
          (J.blowup).ord (e.symm (algebraMap P₂ (FractionRing P₂) f)) ζ = 0 := by
    obtain ⟨η,z,hη,hz₂,hz₁,hLoc,hOrd,hOther,hUnique⟩ := hFac f hf
    have hzU : (z : X) ∈ U :=
      (originalOffBothCentresAffineOpen_mem k I J (z : X)).mpr
        ⟨hz₂,hz₁,⟨(η : Spec (CommRingCat.of P₂)),hLoc.symm⟩⟩
    refine ⟨η,z,hη,hzU,hLoc,hOrd,hOther,?_⟩
    intro ζ hζ hNe
    obtain ⟨hζ₂,hζ₁,hζ₀⟩ := (originalOffBothCentresAffineOpen_mem k I J (ζ : X)).mp hζ
    exact hUnique ζ hζ₂ hζ₁ hζ₀ hNe
  obtain ⟨_,z,_,hz,_,_,_,_⟩ := hU (MvPolynomial.X (0 : Fin 2)) (show Prime (MvPolynomial.X (0 : Fin 2) : P₂) from MvPolynomial.prime_X).irreducible
  exact ⟨⟨⟨(z : X),hz⟩⟩,hU⟩

end
end BiranII.OriginalAffineFactorOpenOrders
