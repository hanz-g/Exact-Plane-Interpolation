import EPIPaperICommonNefJetMaximal

/-! The two maximal rank alternatives are equivalent to the original exactness equality. -/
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


theorem eval_maximal (m : Ten → ℕ) (v : Ten → K × K) (d : ℕ) :
    planeExact m v (d+1) ↔
      Function.Injective (evaluation m v d) ∨ Function.Surjective (evaluation m v d) := by
  rw [← max_rank_square (sourceEquiv K d).toEquiv (onTargets m v d).toEquiv
    (atSites m v (d+1)) _ jet_square]
  constructor
  · intro h
    rcases le_total (jetLength m) (tri (d+1)) with a|a
    · exact Or.inr (space_onto _ _ _ a h)
    exact Or.inl ((space_empty _ _ _).mp (h.trans (Nat.sub_eq_zero_of_le a)))
  rintro (h|h)
  · have z := (space_empty _ _ _).mpr h
    have l := space_lower m v (d+1)
    rw [planeExact]
    omega
  have e := (atSites m v (d+1)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h,finrank_top,target_dimension,lower_dimension] at e
  rw [planeExact,planeDim]
  omega

theorem cohomological_rank (d : ℕ) (m : Ten → ℕ) :
    (Function.Injective (evaluation m v d) ∨ Function.Surjective (evaluation m v d)) ↔
    Module.finrank K (Cohomology (strict v (coords d m)) 1) =
      (-euler K (system (ten i) d m)).toNat := by
  rw [← eval_maximal,first_iff i,betti_strict]


end
end EPI.Incidence.Coble.GeometricNef
