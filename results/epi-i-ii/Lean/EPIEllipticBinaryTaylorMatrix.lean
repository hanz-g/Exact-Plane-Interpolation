import EPIEllipticBinaryInitialPair

/-! In the special fibre the normalized jet matrix is upper triangular with all diagonal entries one. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
local notation "P₁" => PowerSeries (PowerSeries K)
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable [CharZero K]


open Matrix

def primitive (ξ : P₀) (t : ℕ) (i : Fin (n+1)) : P₁ :=
  fibre ξ (atom K t 0) ^ i.rev.val * fibre ξ (oddPart K t) ^ i.val

def triangle (ξ : P₀) (t n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) P₀ :=
  .of fun j i => coeff j (primitive ξ t i)

theorem triangle_entry (p : 0 < t) (ξ : P₀) (j i : Fin (n+1)) :
    constantCoeff (triangle ξ t n j i) =
      constantCoeff ξ ^ (i.val-j.val) * (i.val.choose j.val : K) := by
  rw [triangle,Matrix.of_apply,← coeff_map,primitive,map_mul,map_pow,map_pow,
    first p,second p,one_pow,one_mul]
  have h := Polynomial.coeff_X_add_C_pow (constantCoeff ξ) i.val j.val
  rw [← Polynomial.coeff_coe,Polynomial.coe_pow,Polynomial.coe_add,
    Polynomial.coe_X,Polynomial.coe_C] at h
  exact h

theorem triangle_det (p : 0 < t) (ξ : P₀) (n : ℕ) :
    constantCoeff (triangle ξ t n).det = 1 := by
  rw [RingHom.map_det,Matrix.det_of_isUpperTriangular]
  · apply Finset.prod_eq_one
    intro i _
    change constantCoeff (triangle ξ t n i i) = 1
    rw [triangle_entry p,Nat.sub_self,pow_zero,Nat.choose_self,Nat.cast_one,one_mul]
  intro j i e
  change constantCoeff (triangle ξ t n j i) = 0
  rw [triangle_entry p,Nat.choose_eq_zero_of_lt (show i.val < j.val from e),Nat.cast_zero,mul_zero]

end
end EPI.Elliptic.Binary
