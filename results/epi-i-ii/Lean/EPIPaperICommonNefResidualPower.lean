import EPIPaperICommonNefRationalCase

/-! The fixed residual class in the Picard group is the twist by the power of the actual ideal. -/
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
open TauCeti.AlgebraicGeometry (projectiveLine)
attribute [local instance] overClosed
variable {B : Div} {C : (general v).IdealSheafData}

theorem signed_residual (A : Div) (a : ℕ) (c : C.IsEffectiveCartier)
    (e : divisor c = signed i B) :
    signed i (A-a • B) = signed i A * (mk c.toInvertibleSheaf)^a := by
  rw [signed_sub,← Nat.cast_smul_eq_nsmul ℤ,signed_scale,zpow_natCast,← e,divisor,inv_pow,div_inv_eq_mul]

theorem actual_euler (A : Div) : euler K (signed i A) = TwoWeights.euler A := chi_signed i A

theorem actual_pair (A : Div) (c : C.IsEffectiveCartier) (e : divisor c = signed i B) :
    classIntersectionNumber K (general v) (signed i A) (divisor c) = pair A B ∧
    classIntersectionNumber K (general v) (divisor c) (divisor c) = Coble.norm B := by
  rw [e,signed_intersection,signed_intersection]
  exact ⟨rfl,rfl⟩

end
end EPI.Incidence.Coble.GeometricNef
