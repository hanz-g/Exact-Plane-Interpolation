import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Ideal.Operations

/-! Specialized X-adic completeness of actual formal power series. Coefficientwise direct proof
avoids importing general MvPowerSeries adic algebra machinery. Used only to lift the same
original selected étale parameter to a genuine complete DVR. -/
namespace BiranII.PowerSeriesAdicCompleteWarm
open Ideal
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "B" => (PowerSeries k)
local notation "X" => (PowerSeries.X : B)
local notation "I" => (Ideal.span ({X} : Set B))

theorem actual_powerSeries_Xadic_coeff_iff (n : ℕ) (a b : B) :
    a ≡ b [SMOD ((I ^ n) • (⊤ : Submodule B B))] ↔
      ∀ i < n, PowerSeries.coeff i a = PowerSeries.coeff i b := by
  rw [SModEq.sub_mem]
  change a - b ∈ (I ^ n) • (⊤ : Ideal B) ↔ _
  rw [Ideal.smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton,PowerSeries.X_pow_dvd_iff]
  simp only [map_sub,sub_eq_zero]

theorem actual_powerSeries_Xadic_complete : IsAdicComplete I B := by
  have hHaus : IsHausdorff I B := by
    refine ⟨?_⟩
    intro a h
    apply PowerSeries.ext
    intro i
    exact (actual_powerSeries_Xadic_coeff_iff k (i+1) a 0).mp (h (i+1)) i
      (Nat.lt_succ_self i)
  have hPrec : IsPrecomplete I B := by
    refine ⟨?_⟩
    intro f hf
    let L : B := PowerSeries.mk (fun i => PowerSeries.coeff i (f (i+1)))
    refine ⟨L,?_⟩
    intro n
    apply (actual_powerSeries_Xadic_coeff_iff k n (f n) L).mpr
    intro i hi
    change PowerSeries.coeff i (f n) =
      PowerSeries.coeff i (PowerSeries.mk (fun i => PowerSeries.coeff i (f (i+1))))
    rw [PowerSeries.coeff_mk]
    exact ((actual_powerSeries_Xadic_coeff_iff k (i+1) (f (i+1)) (f n)).mp
      (hf (Nat.succ_le_of_lt hi)) i (Nat.lt_succ_self i)).symm
  exact { toIsHausdorff := hHaus, toIsPrecomplete := hPrec }

end
end BiranII.PowerSeriesAdicCompleteWarm
