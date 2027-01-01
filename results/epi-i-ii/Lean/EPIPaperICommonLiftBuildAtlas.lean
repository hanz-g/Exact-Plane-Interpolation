import EPIPaperISectionCurveStrict
import EPI.SeamIntegralFiberTransform
import EPI.SeamIntegralFiberPlane
import EPIPaperICommonLiftReferenceRegion

/-! Prime marked curves meeting at one unmarked point require no chart hypotheses. The same frame construction works for every signed pair of twists. -/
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
variable {R : Type u} [CommRing R]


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

open Scheme.IdealSheafData
open IntegralFiber (primePoint)

variable {A' : Div} {F' : Bin K} {C' : Realized K (strict v A')}


variable [Infinite K] (X : EquationData S C F w)
  {T : Thickening (parameter b S.e) (Thickening.central S.g)}
  {e : strict v A ≅ (pullback S.g).obj (strict b A)}
  {hp : T.p = Thickening.quotient S.g}
  (M : Presentation C S.g T (markedLine S.sep A) e hp (S.line A))

theorem integral_actual (i : Function.Injective v) (a : Actual v A F)
    (C : Realized K (strict v A)) (p : Prime F) : IsIntegral C.ideal.subscheme := by
  rw [SectionCurve.actual_ideal i a C]
  exact IntegralFiber.actual (separate i) a p

theorem build_atlas (p : Prime F) (m : MeetsAway C C')
    (c : (planeEquiv S.distinct A' C'.section₀).val = F') :
    ∃ L : ∀ D₁ D₂ : Div, Disk.PlaneAtlas S.distinct C C' X.actual D₁ D₂ F' w,
      ∀ D₁ D₂, (L D₁ D₂).model = M.row := by
  have := CentreCohomology.integral (separate S.distinct)
  have := integral_actual S.distinct X.actual C p
  obtain ⟨B,l,u⟩ := m.locate S
  have h := B.complete X C' c p (SectionCurve.actual_ideal S.distinct X.actual C) l u
  exact ⟨fun D₁ D₂ => B.plane_atlas X M D₁ C' F' h D₂,fun _ _ => rfl⟩

end
end EPI.Incidence.Coble.TwoWeights.Lift
