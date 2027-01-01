import EPIEllipticBinaryAutomorphy

/-! Indexing binary coefficients after taking the adjugate in the original coordinate. -/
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


def gauge (K : Type*) [Field K] (h : ℤ) (n i : ℕ) : LaurentSeries K :=
  (-1 : LaurentSeries K)^i * (parameter K).val ^ (-(h*n*i) : ℤ)

theorem gauge_ne (K : Type*) [Field K] (h : ℤ) (n i : ℕ) : gauge K h n i ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (zpow_ne_zero _ (parameter K).ne_zero)

def doubleIndex (h N : ℤ) (A : Fin (n+1) → ℤ → L₀)
    (i : Fin (n+1)) (v : ℤ) : L₀ :=
  if Even (v+N-i.val) then gauge K h n i.val * A i ((v+N-i.val)/2) else 0

theorem double_at (i : Fin (n+1)) (j : ℤ) :
    doubleIndex h N A i (2*j+i.val-N) = gauge K h n i.val * A i j := by
  have e : Even (2*j+(i.val:ℤ)-N+N-i.val) := by rw [Int.even_iff]; omega
  rw [doubleIndex,ite_eq_left e,show (2*j+(i.val:ℤ)-N+N-i.val)/2 = j by omega]

theorem double_injective (h N : ℤ) :
    Function.Injective (doubleIndex (K:=K) (n:=n) h N) := by
  intro f g w
  funext i j
  apply mul_left_cancel₀ (gauge_ne K h n i.val)
  rw [← double_at (N:=N),← double_at (N:=N),w]

theorem rev_sign (i : Fin (n+1)) :
    (-1 : L₀)^i.rev.val * (-1 : L₀)^n = (-1 : L₀)^i.val := by
  rw [← pow_add,show i.rev.val+n = i.val + 2*i.rev.val by rw [Fin.val_rev];omega,
    pow_add,pow_mul,neg_one_sq,one_pow,mul_one]

end
end EPI.Elliptic.Binary
