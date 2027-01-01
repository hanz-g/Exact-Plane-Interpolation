import EPIPellThrough8207
import EPIPaperICommonNefJetArticle

/-! Unconditional extent of Theorem A with the projective-plane evaluation included. -/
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
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open BiranII.OriginalSelectedPlaneHomogeneousSections
open EPI.CobleOriginalPlaneExactSquareEvaluation
open EPI.TenSmall EPI.Sextic
variable {d n : ℕ} {m : Ten → ℕ}
attribute [local instance] planeOver
open EPILinearEquivCokernelOfSquare
open EPI.Roster.Direct

theorem theorem_1_1_range (g : EPI.Ten.VeryGeneral v)
    (b : n ≤ 8207 ∨ 721*d ≤ 2280*n ∨ 721*n+38 ≤ 228*d) : HomogeneousAt g.inj d n := by
  rw [at_minimum g,χ_pospart,← length_eq,genericDim_eq_iff]
  rcases b with l|l
  · exact EPI.Roster.Five.Window8207.certified n l _
  exact EPI.Ten.prime_of_cones (.inr l)

theorem at_first (g : EPI.Ten.VeryGeneral v) :
    HomogeneousAt g.inj 6663 2107 := theorem_1_1_range g (Or.inl (by decide))

theorem first_value (h : HomogeneousAt i d n) :
    betti K (homogeneousLine i d n) 1 = (-(χ d n)).toNat := by
  have e := (first_iff i d _).mp ((homogeneous_iff i d n).mp h)
  rwa [equal_chi] at e

theorem all_iff (g : EPI.Ten.VeryGeneral v) :
    Homogeneous g.inj ↔ AllEqual :=
  forall_congr' fun d => forall_congr' fun n => at_minimum g d n


end
end EPI.Incidence.Coble.GeometricNef
