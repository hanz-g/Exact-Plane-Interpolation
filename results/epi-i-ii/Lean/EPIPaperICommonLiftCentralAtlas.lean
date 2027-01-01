import EPIPaperICommonLiftPresentationOnOverlap
import EPIPaperICommonLiftBuildAtlas

/-! The central coordinate and both frames of an actual atlas on any ordinary overlap -/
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
variable {i : Function.Injective v} {Y : Actual v A F}
  {C' : Realized K (strict v D₀)} {s : Bin K} {D H : Div}

def CentralAtlas (L : Disk.PlaneAtlas i C C' Y D H s w) : Prop :=
  Nonempty L.chart.ref.domain ∧
  ∀ {U : (Surface (coordinates v)).Opens}
    (q : U ≤ down (coordinates v) ⁻¹ᵁ face K 0)
    (t : U ≤ down (coordinates v) ⁻¹ᵁ outside (coordinates v))
    {P W : C.ideal.subscheme.Opens} (h : P ≤ C.ideal.subschemeι ⁻¹ᵁ U)
    (p : W ⟶ P) (k : W ⟶ L.chart.ref.domain),
      ((conormalFrame C (ordinaryOnCurve q t i C A h)).restrict p).section₀ =
          (L.chart.ref.good.projects.choose.restrict k).section₀ ∧
      ((ordinaryOnCurve q t i C D h).restrict p).section₀ =
          (L.chart.ref.twist.restrict k).section₀ ∧
      ∀ z, baseMap k (L.chart.φ (res F z)) =
        affineRing (centralProjection C) (p.le.trans (h.trans (C.ideal.subschemeι.preimage_mono q))) z

theorem Front.central [IsIntegral C.ideal.subscheme] [IsIntegral (Surface (coordinates v))] (B : Front S C)
    (r : B.Reads X C' s) :
    CentralAtlas (B.plane_atlas X M a C' s r H) :=
  ⟨r.live,fun {_U} q t {_P W} h p (k : W ⟶ B.region.domain) =>
    let a₀ := B.both_frames X M a q t S.distinct h p k
    ⟨a₀.1,a₀.2,B.restricted_φ k _ X⟩⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
