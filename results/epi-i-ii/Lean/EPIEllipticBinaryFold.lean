import EPIEllipticBinaryAutomorphy

/-! Passing from signed to unsigned frequencies counts the zero mode exactly once. -/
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


theorem half_double (x : P₁) : half K * (x+x) = x := by
  rw [mul_add,← add_mul,half_add,one_mul]

theorem fibre_sum (ξ : P₀) (p : Decay f) (s : ∀ d, f (-d) = f d) :
    HasSum (fun d : ℕ => C (f d) * grouped (X+C ξ) d) (fibre ξ f) := by
  have e := (((double_sum (X+C ξ) p).nat_add_neg).mul_left (half K)).sub
    (hasSum_ite_eq (0:ℕ) (C (f 0)))
  rw [show tr (X+C ξ) 0 = 2 from rfl, mul_two, mul_add (half K),half_double,
    add_sub_cancel_right] at e
  apply e.congr_fun
  intro d
  rw [s,tr_neg,half_double,tr,Int.natAbs_natCast,grouped]
  by_cases h : d = 0
  · subst d
    simp [tracePoly,mul_two]
  simp [h]

def onFibre (ξ : P₀) (f : ℤ → P₀) := PowerSeries.map (includePS K) (fibre ξ f)

theorem fibre_coeff_sum (ξ : P₀) (p : Decay f) (s : ∀ d, f (-d) = f d) (j : ℕ) :
    HasSum (fun d : ℕ => includePS K (f d) * jet (includePS K ξ) d j)
      (coeff j (onFibre ξ f)) := by
  have e := ((WithPiTopology.hasSum_iff_hasSum_coeff _).mp (fibre_sum ξ p s) j).map
    (includePS K) laurent_continuous
  rw [onFibre,coeff_map]
  apply e.congr_fun
  intro d
  rw [Function.comp_apply,coeff_C_mul,map_mul]
  have h := grouped_map (PowerSeries.map (includePS K)) (X+C ξ) d
  change PowerSeries.map (includePS K) _ =
    grouped (PowerSeries.map (includePS K) (X+C ξ)) d at h
  rw [map_add,map_X,map_C] at h
  rw [← coeff_map,h,trace_power_series]

end
end EPI.Elliptic.Binary
