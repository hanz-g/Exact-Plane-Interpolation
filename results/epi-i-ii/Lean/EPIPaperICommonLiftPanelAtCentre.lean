import EPIPaperICommonLiftOnRadius
import EPIPaperICommonLiftPanelExpansion

/-! On the moving blow-up the error term in the equation is the given row of Hasse jets. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter Hartogs BinaryFrame Bridge
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Proj.twistingSheaf
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u



open Copies (SpecOf)
open EPIPaperI.CriticalActualRelativeReesSecondProjectiveFrame
open RadialChart (radius restrictRing RingOf)

open Transverse EPI.Incidence.Coble.Normal MarkedSlice EPI.Incidence.Coble.Smoothing
open Seam Cusp CentralJets
attribute [local instance 2100] Field.toCommRing


def Expanded {R : Type u} [CommRing R] (b : R × R) (i : Fin 2) (m : ℕ)
    (F : Bin R) (e : R) (z : Bin R) : Prop :=
  moving b i F = MvPolynomial.X 0 ^ m * PlaneBlowup.strict b i m F + MvPolynomial.C e * z

variable {K : Type u} [Field K] {v : Ten → K × K} {a : Div}
  {f : Bin K} (w : Motion K) (F : Bin (D K))
  (r : MvPolynomial.map (residue K) F = f) (t : f ∈ sections v a) (j : Ten) (i : Fin 2)

include r t in
theorem expanded :
    Expanded (movingSites v w j) i (ordersOf a j) F DualNumber.eps
      (MvPolynomial.map (liftK K) (CentralJets.correction (motionRow v a w F) j i)) :=
  centre_error w F r t j i

end
end EPI.Incidence.Coble.TwoWeights.Lift
