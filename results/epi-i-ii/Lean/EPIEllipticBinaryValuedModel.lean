import EPIEllipticBinaryMarkedIdentification
import EPIEllipticTateLineKernelComparison
import Mathlib.Topology.Algebra.Valued.NormedValued

/-! Endow the Laurent field with a norm inducing its original uniformity. All prior formal series keep their topology. -/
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
variable {P : (LaurentSeries K)ˣ} {ξ : PowerSeries K}
    {U : Fin (n+1) → PowerSeries (LaurentSeries K)}
    {Y : PowerSeries (PowerSeries (LaurentSeries K))}
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {D : Coble.Div} {l : ℕ → ℤ} (s : Torus K D)


open scoped Classical


open EPI.Elliptic.TateLine (Germ Centre BinaryKernel ScalarKernel)
open EPI.Elliptic.Homogeneous (form)
variable {u : P₀ˣ}

open WithZero
open scoped NNReal


open MonoidWithZeroHom.ValueGroup₀

omit [CharZero K] in
theorem v_parameter (K : Type*) [Field K] :
    (Valued.v ((parameter K).val) : ℤᵐ⁰) < 1 := by
  have h := LaurentSeries.valuation_X_pow K 1
  rw [pow_one,Nat.cast_one] at h
  change Valued.v (HahnSeries.ofPowerSeries ℤ K X) < (1 : ℤᵐ⁰)
  rw [h,← WithZero.exp_zero,WithZero.exp_lt_exp]
  decide

@[instance_reducible]
def laurentRank (K : Type*) [Field K] :
    Valuation.RankOne (Valued.v : Valuation (LaurentSeries K) ℤᵐ⁰) := by
  let v := (Valued.v : Valuation (LaurentSeries K) ℤᵐ⁰)
  have : v.IsNontrivial := (Valuation.isNontrivial_iff_exists_lt_one v).mpr
    ⟨(parameter K).val,(parameter K).ne_zero,v_parameter K⟩
  exact Classical.choice ((Valuation.nonempty_rankOne_iff_mulArchimedean (v:=v)).mpr
    (MulArchimedean.comap embedding.toMonoidHom embedding_strictMono))

omit [CharZero K] in
theorem v_point (u : P₀ˣ) : (Valued.v (point u).val : ℤᵐ⁰) = 1 := by
  have l (w : P₀ˣ) : (Valued.v (point w).val : ℤᵐ⁰) ≤ 1 :=
    (LaurentSeries.val_le_one_iff_eq_coe K _).mpr ⟨w.val,rfl⟩
  refine le_antisymm (l _) ?_
  have e := mul_le_mul_of_nonneg_left (l u⁻¹) (show 0 ≤ (Valued.v (point u).val : ℤᵐ⁰) from zero_le)
  rw [← map_mul,← Units.val_mul,point,point,← map_mul,mul_inv_cancel,
    map_one,Units.val_one,map_one,mul_one] at e
  exact e

end
end EPI.Elliptic.Binary
