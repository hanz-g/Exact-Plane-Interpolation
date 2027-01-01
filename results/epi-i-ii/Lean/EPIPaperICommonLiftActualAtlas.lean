import EPIPaperICommonReadOnStrict
import EPIPaperICommonLiftCurveCoverage

/-! Assemble all local lifts in the same row; only the properties of the fixed affine reference region remain. -/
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

attribute [local instance] BinaryFrame.row_coherent overClosed
variable [IsIntegral C.ideal.subscheme] {D₁ : Div} (C' : Realized K (strict v D₁)) (f : Bin K)


structure Front.Reads (B : Front S C) (X : EquationData S C F w)
    (C' : Realized K (strict v D₁)) (f : Bin K) : Prop where
  live : Nonempty B.region.domain
  faithful : Function.Injective (B.φ X)
  inside : ((traceIdeal C C'.ideal).support : Set C.ideal.subscheme) ⊆ B.region.domain
  cross : B.φ X (res F f) ∈ (traceIdeal C C'.ideal).ideal
    ⟨B.region.domain,B.region.affine⟩

def Front.atlas (h : B.Reads X C' f) :
    OnDivisor C M.row C'.ideal (markedLine (separate S.distinct) a) X.actual a f w where
  ref := B.ref X M a
  inside := h.inside
  φ := B.φ X
  faithful := h.faithful
  cross := h.cross
  cover x _ := B.all_points X M a h.live x

def Front.plane_atlas (h : B.Reads X C' f) (d : Div) :
    Disk.PlaneAtlas S.distinct C C' X.actual a d f w where
  model := M.row
  chart := B.atlas X M a C' f h
  residual := S.twist C d B.panel B.region
  compare t := read_plane S.distinct S.σ S.τ S.retract S.sep S.g S.plane
    (S.line d) (S.square d) B.plane B.clean C.ideal.subschemeι B.region.inside t

end
end EPI.Incidence.Coble.TwoWeights.Lift
