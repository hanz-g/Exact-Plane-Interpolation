import EPIPaperICommonLiftCentralEquation

/-! The equation and its correction as actual sections on the moving surface. -/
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
/-- Keep the ring instance folded across the projective surface and its sheaves. -/
abbrev markedRing (K : Type u) [Field K] : CommRing (D K) := inferInstance
attribute [local instance 2600] markedRing
variable {K : Type u} [Field K] {v : Ten → K × K} {a : Div}
  {f : Bin K} (w : Motion K) {j : Ten}
  (h : Separated (coordinates (movingSites v w)))
  (L : ProjectiveMarks.Window (coordinates (movingSites v w)) j) (i : Fin 2)
  (H : planeGrading (D K) a.1.toNat)
  (r : MvPolynomial.map (residue K) (Hartogs.value H) = f) (t : f ∈ sections v a)


def centre_eq (r : MvPolynomial.map (residue K) (Hartogs.value H) = f)
    (t : f ∈ sections v a) :
    (exceptionalPanel h L i).Equation a H (parameter (movingSites v w) DualNumber.eps) :=
  on_disc h L i H (expanded w (Hartogs.value H) r t j i)

theorem centre_off :
    (centre_eq w h L i H r t).off = radiusRing h L i
      (MvPolynomial.map (liftK K) (CentralJets.correction (motionRow v a w (Hartogs.value H)) j i)) :=
  disc_off h L i H (expanded w (Hartogs.value H) r t j i)

end
end EPI.Incidence.Coble.TwoWeights.Lift
