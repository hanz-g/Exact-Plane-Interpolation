import EPIEllipticBinaryOnlySection

/-! Evaluation of a folded theta series at the trace of a unit unfolds to the signed Laurent series. -/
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
variable {Z : Fin 2 → ℤ → LaurentSeries K}


def traceAt (P : P₀ˣ) := P.val + (P⁻¹).val

theorem trace_root (P : P₀ˣ) (d : ℤ) : tr (traceAt P) d =
    (P^d).val + (P^(-d)).val := by
  have h (n : ℕ) : tr (traceAt P) n = (P^(n:ℤ)).val + (P^(-(n:ℤ))).val := by
    rw [tr,traceAt,Int.natAbs_natCast,tracePoly_calc (Units.mul_inv P),zpow_natCast,
      zpow_neg,← inv_zpow,zpow_natCast,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
  rcases le_total 0 d with p|p
  · have u := h d.natAbs
    rwa [show (d.natAbs:ℤ) = d by omega] at u
  have u := h d.natAbs
  rwa [show (d.natAbs:ℤ) = -d by omega,tr_neg,neg_neg,add_comm] at u

theorem trace_centre (ξ : P₀) (d : ℤ) : constantCoeff (tr (X+C ξ) d) = tr ξ d := by
  rw [tr,tr,tracePoly_map,map_add,constantCoeff_X,constantCoeff_C,zero_add]

end
end EPI.Elliptic.Binary
