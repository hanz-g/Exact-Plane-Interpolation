import EPIPaperICommonLiftEquationData

/-! A panel and any affine part of the divisor inside it give a chart in the actual extension. -/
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


structure Region {Y Z : Scheme.{u}} (j : Z ⟶ Y) (U : Y.Opens) where
  domain : Z.Opens
  affine : IsAffineOpen domain
  inside : domain ≤ j ⁻¹ᵁ U

def EquationData.locate (E : X.at_panel P) (r : Region (C.through S.g) P.domain) :
    Neighborhood C S.g (markedLine S.sep A) (S.line A) where
  ambient := P.domain
  region := r.domain
  affine := r.affine
  inside := r.inside
  frame := P.line A
  equation := E.eqn
  fiber := X.fiber E

def MarkedFibre.twist (S : MarkedFibre v b) (C : Realized K (strict v A)) (a : Div)
    (P : Panel b) (r : Region (C.through S.g) P.domain) :
    LineFrame ((pullback C.ideal.subschemeι).obj (strict v a)) r.domain :=
  transport S.g (S.line a) C.ideal.subschemeι r.inside (P.line a)

def EquationData.open_chart (E : X.at_panel P) (r : Region (C.through S.g) P.domain) :
    BinaryFrame.Chart M.row.i M.row.p
      ((pullback C.ideal.subschemeι).obj (strict v a)) :=
  M.chart (X.locate E r) (S.twist C a P r)

end
end EPI.Incidence.Coble.TwoWeights.Lift
