import EPIPaperICommonNefSignedSections
import EPIPaperICommonNefSignedH0
import EPIPaperICommonApplicationNonzeroSignedRestriction
import EPIPaperICommonLatticeConormal

/-! The adjunction correction for the slow class is a cubic through the nine other points. The strict dimension jump needs no general position. -/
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

theorem cubic_jump [Infinite K] :
    betti K (signed i canonical) 0 < betti K (signed i (canonical + slow)) 0 := by
  have z : betti K (signed i canonical) 0 = 0 := by
    by_contra y
    have u := ((effective_iff_sections i canonical).mpr (Nat.pos_of_ne_zero y)).1
    exact (show ¬ 0 ≤ canonical.1 by decide) u
  rw [z,signed_sections i _ (by decide)]
  exact (show 0 < tri ((canonical + slow).1.toNat + 1) -
    jetLength (ordersOf (canonical + slow)) by decide +kernel).trans_le (space_lower _ _ _)

end
end EPI.Incidence.Coble.TwoWeights.Applications
