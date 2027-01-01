import EPIPaperICommonNefJetFiniteRemainder

/-! The same very general blowup realizes the cap, strict Nagata positivity, and every homogeneous system off the remaining finite list. -/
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

def SectionNine (i : Function.Injective v) : Prop :=
  LargeScale i equalUnit ∧ ClosedConclusion i equalUnit ∧
  (Real.sqrt 10,fun _ => 1) ∈ cone K (ten i) ∧
  Strict i (Real.sqrt 10) (fun _ => 1) ∧
  ∃ M : ℕ, (Homogeneous i ↔ missing M) ∧
    ∀ d n : ℕ, (n ≤ 8207 ∨ M ≤ n ∨ ¬ Strip d n) → HomogeneousAt i d n

theorem section_nine [CharZero K] (g : EPI.Ten.VeryGeneral v) (a : sequenceRank equalUnit) :
    SectionNine g.inj := by
  have h := (proposition_9_1_iff g).mpr a
  obtain ⟨M,t,l,f⟩ := finite_reduction a
  refine ⟨h,(corollary_9_5 g).mp h,(geometric_nagata_iff g).mpr l,strict_nagata g l,M,
    (all_iff g).trans (f.trans (remaining g M)),?_⟩
  rintro d n (p|p|p)
  · exact theorem_1_1_range g (.inl p)
  · exact (at_minimum g d n).mpr (t n p d)
  exact (at_minimum g d n).mpr ((g.minimum _ _).symm.trans (EPI.Ten.Nagata.off_strip l g p))

theorem section_nine_iff [CharZero K] (g : EPI.Ten.VeryGeneral v) :
    SectionNine g.inj ↔ sequenceRank equalUnit :=
  ⟨fun t => t.1.necessary _,section_nine g⟩


end
end EPI.Incidence.Coble.GeometricNef
