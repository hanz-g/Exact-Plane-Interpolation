import EPIEllipticBinaryTaylorMatrix

/-! The original fibre matrix has exactly the expected column factors, with a unit of constant term one. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable [CharZero K]


open Matrix

def fibreMatrix (ξ : P₀) (t n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) L₀ :=
  .of fun j i => coeff j (basisTerm ξ t i)

theorem unscale (q : 0 < t) (ξ : P₀) (i : Fin (n+1)) :
    basisTerm ξ t i =
    C ((parameter K).val ^ (t*i.val)) * PowerSeries.map (includePS K) (primitive ξ t i) := by
  unfold basisTerm theta onFibre primitive
  simp only [odd_formula q,map_mul,map_pow,map_C,mul_pow,pow_mul]
  rw [mul_left_comm]
  rfl

theorem factor_det (p : 0 < t) (ξ : P₀) (n : ℕ) :
    (fibreMatrix ξ t n).det =
      (∏ i : Fin (n+1), (parameter K).val ^ (t*i.val)) * includePS K (triangle ξ t n).det := by
  rw [RingHom.map_det,← Matrix.det_mul_row]
  apply congrArg Matrix.det
  ext j i
  rw [fibreMatrix,Matrix.of_apply,unscale p,coeff_C_mul,coeff_map]
  rfl

theorem fibre_unit (p : 0 < t) (ξ : P₀) (n : ℕ) : IsUnit (fibreMatrix ξ t n).det := by
  rw [factor_det p,isUnit_iff_ne_zero]
  apply mul_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (parameter K).ne_zero
  apply (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
  intro e
  have h := triangle_det p ξ n
  rw [e,map_zero] at h
  exact zero_ne_one h

end
end EPI.Elliptic.Binary
