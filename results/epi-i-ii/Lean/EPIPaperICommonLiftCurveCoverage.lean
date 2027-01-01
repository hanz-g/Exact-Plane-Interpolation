import EPIPaperICommonLiftMeetEveryPoint

/-! The actual marked charts have no missing point. This uses only nonemptiness of the fixed reference region and integrality. -/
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

variable (B : Front S C) [IsIntegral (Surface (coordinates v))]


variable [IsIntegral C.ideal.subscheme]

theorem Front.all_points (n : Nonempty B.region.domain) (x : C.ideal.subscheme) :
    ∃ (D : BinaryFrame.Chart M.row.i M.row.p ((pullback C.ideal.subschemeι).obj (strict v a)))
      (_ : x ∈ D.domain) (U : C.ideal.subscheme.Opens)
      (t : Transition (M:=conormalBundle C.cartier) (B.ref X M a) D U),
      PatchEquation X.actual a w (B.φ X) t := by
  rcases panel_cover S.sep (C.through S.g x) with ⟨m,V,q,t,p⟩|⟨j,L,m,p⟩
  · obtain ⟨r,u,⟨o⟩⟩ := B.region.around n p
    let P := ordinary S.sep m q t
    let E : X.at_panel P := ordinary_eq S.sep X.H (parameter b S.e) m q t
    exact ⟨X.open_chart M a E r,u,o.domain,B.transition X M a E r o,
      B.plain_test X M a m q t r o⟩
  obtain ⟨r,u,⟨o⟩⟩ := B.region.around n p
  exact ⟨X.open_chart M a (X.at_mark L m) r,u,o.domain,
    B.transition X M a (X.at_mark L m) r o,B.radius_test X M a L m r o⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
