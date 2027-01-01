import EPIEllipticBinarySplitCompanion

/-! Factor out the unit of the companion in a homogeneous substitution of any degree. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}

variable {S : Type*} [Field S]
local notation "B₀" => PowerSeries S
variable {a u v : PowerSeries S} {x y : Rows S n}
variable {M G : PowerSeries (PowerSeries S)} (δ : PowerSeries S) {d : ℕ}


def twoForms (a : B₀) (U V : Polynomial B₀) (x : Rows S n) : Polynomial B₀ :=
  Polynomial.C a * ∑ j ∈ Finset.range (n+1), U^j * V^(n-j) * Polynomial.C (fromTop x j)

theorem twoForms_scale (a b : B₀) (U V : Polynomial B₀) (x : Rows S n) :
    twoForms a (Polynomial.C b * U) (Polynomial.C b * V) x =
      twoForms (a*b^n) U V x := by
  rw [twoForms,twoForms,map_mul,map_pow,mul_assoc]
  apply congrArg (Polynomial.C a * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have p := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [mul_pow,mul_pow,show Polynomial.C b ^ n = Polynomial.C b ^ j * Polynomial.C b ^ (n-j)
    by rw [← pow_add,Nat.add_sub_of_le p]]
  ring

theorem twoForms_align (a : B₀) (k : B₀ˣ) (x : Rows S n) :
    twoForms a (form u v) (Polynomial.C k.val + Polynomial.C δ * form u v) x =
    aligned (a*k.val^n) ((k⁻¹).val*u) ((k⁻¹).val*v) (reframe δ n x) := by
  let L := form ((k⁻¹).val*u) ((k⁻¹).val*v)
  have e : Polynomial.C k.val * L = form u v := by
    unfold L form
    rw [mul_add,← mul_assoc,← map_mul,← map_mul,← mul_assoc,← mul_assoc,Units.mul_inv,one_mul,one_mul]
  have z : Polynomial.C k.val * (1+Polynomial.C δ * L) = Polynomial.C k.val +
      Polynomial.C δ * form u v := by rw [mul_add,mul_one,mul_left_comm,e]
  rw [← z,← e,twoForms_scale,homogeneous_form]
  rfl

end
end EPI.Elliptic.Binary
