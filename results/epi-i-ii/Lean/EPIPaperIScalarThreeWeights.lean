import EPIPaperIScalarPencilMultiplication

/-! Three frame units describe the same comparison in every degree. Use the frame for the quadratic trace pencil, the ratio of the two degree-one frames, and the remaining frame at the seed degree. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {m : ℕ} {M L P : InvertibleSheaf X}
    {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData} (c : LineAtlas K I P M L)
attribute [local instance] openAlgebra

variable {U : X.Opens} {T : X.Modules} {r : ℕ}

open EPI.Elliptic.ProductTest EPI.Elliptic.TateLine
open scoped Pointwise
variable {i j x d N : ℕ} {S : Type*} [Field S] [Algebra K S]
local notation "PS" => PowerSeries S
local notation "X₀" => PowerSeries.X

structure FrameUnits (S : Type*) [Field S] where
  φ : PowerSeries S →ₐ[S] PowerSeries S
  pointed : X₀ ∣ φ X₀
  parameter : φ X₀ ∣ X₀
  trace : (PowerSeries S)ˣ
  ratio : (PowerSeries S)ˣ
  residual : (PowerSeries S)ˣ

variable (u : FrameUnits S)

def FrameUnits.factor (d i : ℕ) : PS := u.residual.val * u.trace.val^(d/2) * u.ratio.val^i
def FrameUnits.quadratic (j : ℕ) : PS := u.trace.val * u.ratio.val^j

theorem FrameUnits.factor_unit (d i : ℕ) : IsUnit (u.factor d i) :=
  (u.residual.isUnit.mul (u.trace.isUnit.pow _)).mul (u.ratio.isUnit.pow _)

theorem FrameUnits.multiply (d i j : ℕ) :
    u.quadratic j * u.factor d i = u.factor (d+2) (i+j) := by
  rw [quadratic,factor,factor,show (d+2)/2 = d/2+1 by omega,pow_succ,pow_add]
  ac_rfl

def LineAtlas.systemAt (r x d i : ℕ) :=
  window S r u.φ (u.factor d i) (LinearMap.range (c.powerRead (x+d) i))

def LineAtlas.quadraticAt (r j : ℕ) :=
  window S r u.φ (u.quadratic j) (LinearMap.range (c.quadRead j))

theorem LineAtlas.system_product (h : i ≤ x+d) (k : j ≤ 2) :
    c.quadraticAt u r j * c.systemAt u r x d i ≤ c.systemAt u r x (d+2) (i+j) := by
  unfold systemAt quadraticAt
  rw [← Nat.add_assoc x d 2]
  exact window_product S u.φ (c.multiply_read h k) (u.multiply d i j)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
