import EPIPaperICommonNefProjectiveLine

/-! Each exceptional ideal represents the basis vector with multiplicity minus one. -/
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

open IntegralFiber
open Copies (SpecOf)
variable {f : Bin K} {A : Div}
variable {B : (general v).IdealSheafData} [IsIntegral B.subscheme]


theorem single_weight (v : Ten → K × K) (j : Ten) :
    ExceptionalWeight.weight (coordsOf v) (Pi.single j 1) =
      ExceptionalWeight.point (coordsOf v) j := by
  classical
  unfold ExceptionalWeight.weight
  rw [Finset.prod_eq_single j]
  · simp
  · intro l _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem exceptional_coordinates (j : Ten)
    (c : (ExceptionalWeight.point (coordsOf v) j).IsEffectiveCartier) :
    divisor c = signed i (Coble.exceptional j) := by
  have e : Coble.exceptional j = -coords 0 (Pi.single j 1) := by
    ext k <;> simp [Coble.exceptional,coords,Pi.single_apply]
    split <;> simp
  have p := ExceptionalWeight.cartier (show Separated (coordsOf v) from separate i)
    (ordersOf (coords 0 (Pi.single j 1)))
  have q := congr_divisor p c (by rw [orders]; exact single_weight v j)
  rw [e,signed_neg,signed_of_nonneg i (nonnegative ..),SectionCurve.strictClass]
  simp only [coords,Int.toNat_natCast,total_zero,one_mul]
  exact q.symm

end
end EPI.Incidence.Coble.GeometricNef
