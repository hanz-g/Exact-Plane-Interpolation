import EPIPaperICommonNefJetCohomology

/-! Exactness in either cohomological degree, for one actual marked blowup. -/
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

theorem plane_exact_iff (d : ℕ) (m : Ten → ℕ) :
    planeExact m v (d+1) ↔
    betti K (system (ten i) d m) 0 = (euler K (system (ten i) d m)).toNat := by
  rw [ten_sections,ten_chi,planeExact,expected]
  omega

theorem top_zero (d : ℕ) (m : Ten → ℕ) : betti K (system (ten i) d m) 2 = 0 :=
  signed_h2 i (coords d m) (nonnegative d m).1

theorem first_iff (d : ℕ) (m : Ten → ℕ) :
    planeExact m v (d+1) ↔
    betti K (system (ten i) d m) 1 = (-euler K (system (ten i) d m)).toNat := by
  rw [plane_exact_iff i,surface_euler,top_zero]
  omega

theorem equal_chi (d n : ℕ) :
    euler K (system (ten i) d (EPI.TenSmall.orders n)) = χ d n := by
  rw [ten_chi,expected,length_eq,χ_nat,Nat.cast_mul,Nat.cast_ofNat]


end
end EPI.Incidence.Coble.GeometricNef
