import EPIPaperICommonNefSignedSections

/-! All real marked coordinates, including non-positive and non-isotropic vectors, test the full effective cone. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal Cusp
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs BlowBase
open TwoWeights.Lattice
attribute [local instance] Hartogs.over MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)

variable {w : Ten → ℝ} {U : Set (Ten → ℝ)}

open Scheme.IdealSheafData TopologicalSpace Order
open EPI.PolynomialJet Bridge
variable {X : Scheme.{u}} {I J : X.IdealSheafData}

open TauCeti.AlgebraicGeometry (SchemeWeilDivisor CodimensionOnePoint)
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

open EPI.Ten.Nagata
variable {A : Div}


theorem geometric_iff_cartier [Infinite K] (A : Div) :
    Effective v A ↔
      ∃ B : (general v).IdealSheafData, ∃ c : B.IsEffectiveCartier, divisor c = signed i A := by
  refine ⟨effective_cartier i,?_⟩
  rintro ⟨B,c,e⟩
  obtain ⟨D,p,l⟩ := divisor_coordinates i c
  rwa [signed_injective i (e.symm.trans l)]

theorem all_real [Infinite K] (d : ℝ) (w : Ten → ℝ) :
    (d,w) ∈ cone K (ten i) ↔ Coble.Nef v d w := by
  constructor
  · intro h A g
    obtain ⟨B,c,e⟩ := effective_cartier i g
    have t := h B c
    rwa [e,form_signed] at t
  intro h B c
  obtain ⟨A,p,e⟩ := divisor_coordinates i c
  rw [e,form_signed]
  exact h p

theorem cone_eq [Infinite K] :
    cone K (ten i) = EPI.Directional.nefCone v :=
  Set.ext fun z => all_real i z.1 z.2

include i in
theorem section_signed [Infinite K] {B : (general v).IdealSheafData} (c : B.IsEffectiveCartier) :
    0 < betti K (divisor c) 0 := by
  obtain ⟨A,p,e⟩ := divisor_coordinates i c
  rw [e]
  exact effective_sections i p

end
end EPI.Incidence.Coble.GeometricNef
