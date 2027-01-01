import EPIPaperICommonApplicationRestrictionTrivialJump
import EPIPaperICommonApplicationCubicThroughNine

/-! On any integral slow representative the cubic through the nine double points trivializes K plus the slow class. No canonical bundle computation is needed. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal Cusp
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs BlowBase
open TwoWeights.Lattice
attribute [local instance] Hartogs.over MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)

open EPI.Incidence.Coble.GeometricNef
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open EPI.PolynomialJet Bridge
attribute [local instance] overClosed
variable {S : Realized K (strict v slow)}
open TauCeti.AlgebraicGeometry.LineBundleClass

theorem adjoint_cubic_trivial [Infinite K] (S : Realized K (strict v slow))
    [IsIntegral S.ideal.subscheme] :
    LineBundleClass.pullback S.ideal.subschemeι (signed i (canonical + slow)) = 1 := by
  have : (general v).IsProjectiveOver K := CentreCohomology.projective (coordsOf v)
  have c : GeometricNef.divisor S.cartier = signed i slow :=
    (equation_class i S).trans (signed_of_nonneg i slow_nonneg).symm
  have hint : IsIntegral S.ideal.subscheme := inferInstance
  apply @trivial_restriction_of_jump K _ (general v) _ this (signed i (canonical + slow)) S.ideal hint S.cartier
    (CentreCohomology.dimension (separate i)).le
  · erw [c,signed_intersection]
    decide +kernel
  · have q : mk S.cartier.toInvertibleSheaf = (signed i slow)⁻¹ := by
      erw [← c,GeometricNef.divisor,inv_inv]
    erw [q,signed_add,mul_inv_cancel_right]
    simpa only [signed_add] using cubic_jump i

theorem canonical_conormal [Infinite K] (S : Realized K (strict v slow))
    [IsIntegral S.ideal.subscheme] :
    LineBundleClass.pullback S.ideal.subschemeι (signed i canonical) =
      mk (conormalBundle S.cartier) := by
  have a := adjoint_cubic_trivial i S
  have c : signed i slow = (mk S.cartier.toInvertibleSheaf)⁻¹ :=
    (signed_of_nonneg i slow_nonneg).trans (equation_class i S).symm
  erw [signed_add,c] at a
  erw [LineBundleClass.pullback_mul S.ideal.subschemeι (signed i canonical)
    ((mk S.cartier.toInvertibleSheaf)⁻¹),LineBundleClass.pullback_inv,
    mul_inv_eq_one] at a
  exact a.trans (LineBundleClass.pullback_mk S.ideal.subschemeι _)

end
end EPI.Incidence.Coble.TwoWeights.Applications
