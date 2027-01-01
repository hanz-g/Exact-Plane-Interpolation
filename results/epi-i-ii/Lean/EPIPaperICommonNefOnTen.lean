import EPIPaperICommonNefClosedCone

/-! The marked system on the blow-up of any ten pairwise distinct rational points. -/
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


def coords (t : ℕ) (m : Ten → ℕ) : Div := (t, fun j => m j)

theorem nonnegative (t : ℕ) (m : Ten → ℕ) : Nonnegative (coords t m) :=
  ⟨Int.natCast_nonneg _, fun _ => Int.natCast_nonneg _⟩

theorem orders (t : ℕ) (m : Ten → ℕ) : ordersOf (coords t m) = m := by
  funext j
  simp [ordersOf,coords]

def ten : Marks Ten (general v) where
  toFun z := Additive.ofMul (signed i (coords z.1 z.2))
  map_zero' := by
    change Additive.ofMul (signed i (coords 0 0)) = 0
    rw [show coords 0 0 = 0 by ext <;> simp [coords],signed_zero]
    rfl
  map_add' := by
    rintro ⟨t,m⟩ ⟨d,b⟩
    have h : coords (t+d) (m+b) = coords t m + coords d b := by ext <;> simp [coords]
    change Additive.ofMul (signed i (coords (t+d) (m+b))) = _
    rw [h,signed_add]
    rfl

theorem ten_system (t : ℕ) (m : Ten → ℕ) :
    system (ten i) t m = signed i (coords t m) := rfl

theorem ten_chi (t : ℕ) (m : Ten → ℕ) :
    euler K (system (ten i) t m) = expected t m := by
  rw [ten_system]
  change chi i _ = _
  rw [chi_signed,TwoWeights.Lattice.count (nonnegative t m),orders,expected]
  simp [coords]

end
end EPI.Incidence.Coble.GeometricNef
