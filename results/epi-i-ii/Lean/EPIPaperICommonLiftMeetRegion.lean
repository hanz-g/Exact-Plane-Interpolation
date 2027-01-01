import EPIPaperICommonLiftFrontRegion

/-! Every nonempty affine intersection on the curve lies over the intersection of the two ambient domains. -/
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


structure Meet {Y Z : Scheme.{u}} {j : Z ⟶ Y} {U V : Y.Opens}
    (r : Region j U) (s : Region j V) where
  domain : Z.Opens
  affine : IsAffineOpen domain
  live : Nonempty domain
  left : domain ⟶ r.domain
  right : domain ⟶ s.domain

variable {Y Z : Scheme.{u}} {j : Z ⟶ Y} {U V : Y.Opens}
    {r : Region j U} {s : Region j V} (o : Meet r s)

abbrev Meet.first (_o : Meet r s) : U ⊓ V ⟶ U := homOfLE inf_le_left
abbrev Meet.second (_o : Meet r s) : U ⊓ V ⟶ V := homOfLE inf_le_right

theorem Meet.inside : o.domain ≤ j ⁻¹ᵁ (U ⊓ V) :=
  le_inf (o.left.le.trans r.inside) (o.right.le.trans s.inside)

abbrev Meet.pull := atOpen j o.inside

end
end EPI.Incidence.Coble.TwoWeights.Lift
