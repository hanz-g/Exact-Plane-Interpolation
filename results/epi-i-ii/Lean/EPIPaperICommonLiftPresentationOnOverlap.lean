import EPIPaperICommonLiftCentralFront
import EPIPaperICommonLiftIntrinsicQuotient

/-! The quotient frame of every actual extension model agrees with the ordinary frame for the same marking -/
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

variable (B : Front S C)

theorem Front.projected_frame [IsIntegral (Surface (coordinates v))] :
    (B.ref X M a).good.projects.choose.section₀ =
      (conormalFrame C (S.twist C A B.panel B.region)).section₀ :=
  M.chart_quotient (X.locate (B.form X) B.region) (S.twist C a B.panel B.region)

variable {U : (Surface (coordinates v)).Opens}
  (q : U ≤ down (coordinates v) ⁻¹ᵁ face K 0)
  (t : U ≤ down (coordinates v) ⁻¹ᵁ outside (coordinates v))
  (i : Function.Injective v) {P₀ W : C.ideal.subscheme.Opens}
  (h : P₀ ≤ C.ideal.subschemeι ⁻¹ᵁ U)
  (p : W ⟶ P₀) (k : W ⟶ B.region.domain)

theorem Front.projected_on_overlap [IsIntegral (Surface (coordinates v))] :
    ((conormalFrame C (ordinaryOnCurve q t i C A h)).restrict p).section₀ =
      ((B.ref X M a).good.projects.choose.restrict k).section₀ := by
  refine (conormalFrame_compare C (ordinaryOnCurve q t i C A h) (S.twist C A B.panel B.region)
    p k (B.twist_on_overlap q t i A h p k)).trans ?_
  exact congrArg ((conormalBundle C.cartier).obj.presheaf.map k.op)
    (B.projected_frame X M a).symm

theorem Front.both_frames [IsIntegral (Surface (coordinates v))] :
    ((conormalFrame C (ordinaryOnCurve q t i C A h)).restrict p).section₀ =
        ((B.ref X M a).good.projects.choose.restrict k).section₀ ∧
    ((ordinaryOnCurve q t i C a h).restrict p).section₀ =
        ((B.ref X M a).twist.restrict k).section₀ :=
  ⟨B.projected_on_overlap X M a q t i h p k,B.twist_on_overlap q t i a h p k⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
