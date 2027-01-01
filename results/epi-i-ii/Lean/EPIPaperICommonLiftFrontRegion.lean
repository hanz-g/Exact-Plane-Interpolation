import EPIPaperICommonLiftCurveChart

/-! Keep the affine reference region fixed while the twist and the local panels vary. -/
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


structure Front (S : MarkedFibre v b) (C : Realized K (strict v A)) where
  surface : (Surface (coordinates b)).Opens
  plane : surface ≤ down (coordinates b) ⁻¹ᵁ face R 0
  clean : surface ≤ down (coordinates b) ⁻¹ᵁ outside (coordinates b)
  region : Region (C.through S.g) surface

variable (B : Front S C)

abbrev Front.panel := ordinary S.sep 0 B.plane B.clean

abbrev Front.form : X.at_panel B.panel :=
  ordinary_eq S.sep X.H (parameter b S.e) 0 B.plane B.clean

abbrev Front.ref := X.open_chart M a (B.form X) B.region

abbrev Front.reading := restricted_plane S.τ B.plane (C.through S.g) B.region.inside

include X in
theorem Front.kernel [IsIntegral (Surface (coordinates v))] : B.reading F = 0 :=
  reference_zero S.distinct S.σ S.τ S.retract S.sep S.g S.plane (S.line A) (S.square A)
    B.plane B.clean C B.region.inside X.central

variable [IsIntegral (Surface (coordinates v))]

def Front.φ (X : EquationData S C F w) : Coord F →+* Γ(C.ideal.subscheme,B.region.domain) :=
  quotient_read _ (B.kernel X)

end
end EPI.Incidence.Coble.TwoWeights.Lift
