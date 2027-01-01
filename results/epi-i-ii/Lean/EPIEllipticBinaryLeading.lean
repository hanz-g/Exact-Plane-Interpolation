import EPIEllipticBinaryOdd

/-! A unique primitive frequency determines the entire leading Taylor series. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable [CharZero K]


theorem leading (q : Decay f) (e : ∀ d, f (-d) = f d) (ξ : P₀)
    (r : ℕ) (h : ∀ d : ℕ, constantCoeff (f d) = if d = r then 1 else 0) :
    PowerSeries.map constantCoeff (fibre ξ f) =
      grouped (X+C (constantCoeff ξ)) r := by
  apply PowerSeries.ext
  intro j
  rw [coeff_map]
  have u := ((WithPiTopology.hasSum_iff_hasSum_coeff _).mp (fibre_sum ξ q e) j).map
    constantCoeff (WithPiTopology.continuous_constantCoeff K)
  apply u.unique
  apply (hasSum_ite_eq r _).congr_fun
  intro d
  rw [Function.comp_apply,coeff_C_mul,map_mul,h]
  by_cases l : d = r
  · subst d
    rw [ite_eq_left rfl,ite_eq_left rfl,one_mul,← coeff_map,
      grouped_map (PowerSeries.map (constantCoeff (R:=K))),map_add,map_X,map_C]
  rw [ite_eq_right l,ite_eq_right l,zero_mul]

theorem odd_formula (q : 0 < t) (ξ : P₀) :
    fibre ξ (atom K t 1) = C (X^t) * fibre ξ (oddPart K t) := by
  apply (fibre_sum ξ (atom_decay q 1) (atom_even _ _)).unique
  apply ((fibre_sum ξ (odd_decay q) (odd_even t)).mul_left _).congr_fun
  intro d
  rw [odd_scale,map_mul,mul_assoc]

end
end EPI.Elliptic.Binary
