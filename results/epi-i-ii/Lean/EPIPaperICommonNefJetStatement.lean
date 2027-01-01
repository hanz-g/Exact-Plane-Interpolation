import EPIPaperICommonNefJetLineDimension

/-! Theorem A at one degree and multiplicity. Both the cohomology and the jet map use the actual scheme modules. -/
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
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open BiranII.SelectedOriginalPlaneJetSite
variable (p : K × K)
attribute [local instance] mark_maximal chartAlgebra stalk_localizes
attribute [local instance] groundAt ground_tower
open EPIPaperI.CriticalProperRelativeTwistFrame
attribute [local instance] lineScalars line_tower


def TheoremOneOneAt (v : Ten → K × K) (d n : ℕ) : Prop :=
  Module.finrank K (Cohomology (strict v (coords d (EPI.TenSmall.orders n))) 0) =
    (d+2).choose 2 - 10*(n+1).choose 2 ∧
  (χ d n = 0 → ∃ b : AmbientTop K d ≃ₗ[K] lineJets (EPI.TenSmall.orders n) v d,
    b.toLinearMap = evaluation (EPI.TenSmall.orders n) v d)

def TheoremOneOne (v : Ten → K × K) : Prop := ∀ d n, TheoremOneOneAt v d n

include i in
theorem statement_iff (d n : ℕ) :
    TheoremOneOneAt v d n ↔ planeExact (EPI.TenSmall.orders n) v (d+1) := by
  rw [TheoremOneOneAt,← betti_strict i]
  have a := plane_exact_iff i d (EPI.TenSmall.orders n)
  rw [equal_chi,numerical] at a
  exact ⟨fun h => a.mpr h.1,fun e => ⟨a.mp e,fun z => eval_iso i e ((equal_chi i d n).trans z)⟩⟩

theorem statement_eq (d n : ℕ) : TheoremOneOneAt v d n ↔ HomogeneousAt i d n :=
  (statement_iff i d n).trans (homogeneous_iff i d n).symm

theorem full_eq : TheoremOneOne v ↔ Homogeneous i :=
  forall_congr' fun d => forall_congr' fun n => statement_eq i d n


end
end EPI.Incidence.Coble.GeometricNef
