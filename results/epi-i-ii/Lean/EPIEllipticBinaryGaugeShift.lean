import EPIEllipticBinaryHalfGauge

/-! One period reverses the indices. The quarter power of the parameter gives precisely the exponent in the binary recurrence. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}



variable {x : ℤ}


theorem exponent_shift (i : Fin (n+1)) (v : ℤ) (e : 2*N = n+h)
    (w : Even (v+N-i.val)) :
    -(h*n*i.rev.val) + (4*h*n)*((v+N-i.val)/2) = h*n*(2*v+h) + -(h*n*i.val) := by
  rw [Int.even_iff] at w
  have b : (i.rev.val : ℤ)+i.val = n := by rw [Fin.val_rev];omega
  have c : 2*((v+N-i.val)/2) = v+N-i.val := by omega
  linear_combination -h*(n:ℤ)*b + 2*h*(n:ℤ)*c + h*(n:ℤ)*e

theorem gauge_shift (i : Fin (n+1)) (v : ℤ) (e : 2*N = n+h)
    (w : Even (v+N-i.val)) (r a : L₀) :
    gauge K h n i.rev.val * ((-1:L₀)^n * r * ((parameter K).val^(4*h*n:ℤ))^
      ((v+N-i.val)/2) * a) =
    r * (parameter K).val ^ (h*n*(2*v+h)) * (gauge K h n i.val * a) := by
  rw [gauge,gauge,← zpow_mul]
  have j : (parameter K).val ^ (-(h*n*i.rev.val) : ℤ) *
      (parameter K).val ^ ((4*h*n)*((v+N-i.val)/2)) =
      (parameter K).val ^ (h*n*(2*v+h)) * (parameter K).val ^ (-(h*n*i.val) : ℤ) := by
    rw [← zpow_add₀ (parameter K).ne_zero,← zpow_add₀ (parameter K).ne_zero,
      exponent_shift i v e w]
  calc
    _ = ((-1:L₀)^i.rev.val * (-1:L₀)^n) * r *
        ((parameter K).val ^ (-(h*n*i.rev.val) : ℤ) *
        (parameter K).val ^ ((4*h*n)*((v+N-i.val)/2))) * a := by ring
    _ = _ := by rw [j,rev_sign]; ring

end
end EPI.Elliptic.Binary
