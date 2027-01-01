import EPIPaperICommonNefJetStatement

/-! Unconditional ranges of the full statement, with one remaining degree per multiplicity in the finite reduction. -/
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


theorem theorem_1_1_verified (g : EPI.Ten.VeryGeneral v)
    (b : n ≤ 8207 ∨ 721*d ≤ 2280*n ∨ 721*n+38 ≤ 228*d) :
    TheoremOneOneAt v d n :=
  (statement_eq g.inj d n).mpr (theorem_1_1_range g b)

theorem statement_all (g : EPI.Ten.VeryGeneral v) : TheoremOneOne v ↔ AllEqual :=
  (full_eq g.inj).trans (all_iff g)

theorem statement_strip (g : EPI.Ten.VeryGeneral v) :
    TheoremOneOne v ↔ ∀ d n : ℕ, 8208 ≤ n → Strip d n → TheoremOneOneAt v d n := by
  refine ⟨fun h d n _ _ => h d n,fun h => (full_eq g.inj).mpr ((strip_iff g).mpr ?_)⟩
  exact fun d n a t => (statement_eq g.inj d n).mp (h d n a t)

theorem statement_finite (g : EPI.Ten.VeryGeneral v) (a : SectionNine g.inj) :
    ∃ M : ℕ, (TheoremOneOne v ↔ missing M) ∧
      ∀ d n : ℕ, (n ≤ 8207 ∨ M ≤ n ∨ ¬ Strip d n) → TheoremOneOneAt v d n := by
  obtain ⟨M,h,t⟩ := a.2.2.2.2
  exact ⟨M,(full_eq g.inj).trans h,fun d n b => (statement_eq g.inj d n).mpr (t d n b)⟩


end
end EPI.Incidence.Coble.GeometricNef
