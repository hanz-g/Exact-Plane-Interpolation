import EPIPaperICommonLiftMeetRegion

/-! The actual conormal transition with its three scalar entries, for every divisor class and affine overlap. -/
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
variable {R : Type u} [CommRing R] {d : ℕ}


open Copies (SpecOf)
open EPIPaperI.CriticalActualRelativeReesSecondProjectiveFrame
open RadialChart (radius restrictRing RingOf)

open BlowBase EPI.ActualNormalConnecting
open Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open EPI.PolynomialJet
attribute [local instance] Hartogs.over
attribute [local instance 2100] Field.toCommRing

open EPI.ActualNormalConnecting.Realized
open CentralJets
open EPI.ExtRow
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
variable {K : Type u} [Field K] {v : Ten → K × K} {b : Ten → R × R}
  {A D₀ : Div} {F : Bin K} {w : TestRow A → K}

variable {S : MarkedFibre v b} {C : Realized K (strict v A)}

variable (X : EquationData S C F w)
  {T : Thickening (parameter b S.e) (Thickening.central S.g)}
  {e : strict v A ≅ (pullback S.g).obj (strict b A)}
  {hp : T.p = Thickening.quotient S.g}
  (M : Presentation C S.g T (markedLine S.sep A) e hp (S.line A))
  (a : Div) {P : Panel b}

variable (B : Front S C) (E : X.at_panel P)
  (r : Region (C.through S.g) P.domain) (o : Meet B.region r)


def Front.transition : Transition (M:=conormalBundle C.cartier)
    (B.ref X M a) (X.open_chart M a E r) o.domain :=
  M.transition (X.locate (B.form X) B.region) (S.twist C a B.panel B.region)
    (X.locate E r) (S.twist C a P r) o.left o.right o.first o.second o.inside o.affine o.live
    (baseMap o.second (P.scale A) * coordinateChange B.plane o.first P.coord ^ A.1.toNat)
    (baseMap o.second E.off * coordinateChange B.plane o.first P.coord ^ A.1.toNat)
    (o.pull (baseMap o.second (P.scale a) * coordinateChange B.plane o.first P.coord ^ a.1.toNat))
    (P.change S.sep B.plane B.clean o.first o.second A)
    (E.transition S.sep B.plane B.clean o.first o.second)
    (transport_change S.g (S.line a) C.ideal.subschemeι B.region.inside (B.panel.line a)
      (P.line a) o.first o.second o.inside r.inside o.left o.right _
      (P.change S.sep B.plane B.clean o.first o.second a))

end
end EPI.Incidence.Coble.TwoWeights.Lift
