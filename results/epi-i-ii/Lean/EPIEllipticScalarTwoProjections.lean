import EPIEllipticBinaryCompanionForm
import Mathlib.Algebra.Polynomial.Taylor

/-! In the two line projections a symmetric tensor is a single translated polynomial over the formal disc. -/
namespace EPI.Elliptic.Scalar
open Polynomial
set_option autoImplicit false
noncomputable section
variable {K : Type*} [Field K] {n : ℕ} {s : PowerSeries K}
local notation "P₀" => PowerSeries K
local notation "R₀" => Polynomial (PowerSeries K)


abbrev Coords (K : Type*) (n : ℕ) := Fin (n+1) → PowerSeries K

def binary (x : Coords K n) : R₀ := ∑ i, C (x i) * X ^ i.val

theorem coeff_binary (x : Coords K n) (i : Fin (n+1)) :
    (binary x).coeff i.val = x i := by
  simp [binary,Fin.val_inj]

theorem degree_binary (x : Coords K n) : (binary x).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  omega

def powerScale (t : P₀) (x : Coords K n) : Coords K n :=
  fun i => t^(n-i.val) * x i

def project (t c : P₀) (x : Coords K n) : R₀ :=
  taylor c (binary (powerScale t x))

theorem project_formula (t c : P₀) (x : Coords K n) :
    project t c x =
      ∑ i, C (t^(n-i.val) * x i) * (X+C c)^i.val := by
  unfold project binary
  rw [map_sum]
  simp only [taylor_mul,taylor_C,taylor_X_pow,powerScale]

theorem undo_project (t c : P₀) (x : Coords K n) (i : Fin (n+1)) :
    (taylor (-c) (project t c x)).coeff i.val = t^(n-i.val)*x i := by
  rw [project,taylor_taylor,neg_add_cancel,taylor_zero,coeff_binary]
  rfl

end
end EPI.Elliptic.Scalar
