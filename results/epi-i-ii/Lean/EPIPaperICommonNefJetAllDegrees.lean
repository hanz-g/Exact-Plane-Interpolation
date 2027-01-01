import EPIPaperICommonNefJetHomogeneousRange

/-! Every sheaf cohomology degree is computed on the very same marked surface. -/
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

theorem betti_strict (d : ℕ) (m : Ten → ℕ) (q : ℕ) :
    betti K (system (ten i) d m) q =
      Module.finrank K (Cohomology (strict v (coords d m)) q) := by
  rw [ten_system,signed_of_nonneg i (nonnegative d m),← marked_class]
  exact betti_mk K (markedLine (separate i) (coords d m)) q

theorem vanish_of_number (d : ℕ) (m : Ten → ℕ) (q : ℕ)
    (t : betti K (system (ten i) d m) q = 0) :
    Subsingleton (Cohomology (strict v (coords d m)) q) := by
  rw [betti_strict] at t
  have := projective (Hartogs.coordinates v)
  have : Module.Finite K (Cohomology (strict v (coords d m)) q) :=
    finite_cohomology_of_isProper K (markedLine (separate i) (coords d m)).obj q
  exact (Module.finrank_eq_zero_iff_of_free K _).mp t

include i in
theorem higher_zero (d : ℕ) (m : Ten → ℕ) (q : ℕ) (h : 2 ≤ q) :
    Subsingleton (Cohomology (strict v (coords d m)) q) := by
  rcases h.eq_or_lt with rfl|l
  · exact vanish_of_number i d m 2 (top_zero i d m)
  have := projective (Hartogs.coordinates v)
  apply AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_topologicalKrullDim_lt K
    (markedLine (separate i) (coords d m)).obj
  rw [dimension (separate i)]
  exact_mod_cast l


end
end EPI.Incidence.Coble.GeometricNef
