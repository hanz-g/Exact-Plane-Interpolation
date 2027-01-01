import EPIPaperILocalTwoTests

/-! The two divisions are distinct. The linear factor removes the distinguished direction and the curve parameter removes the allowed pole. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap BiranII
open scoped Polynomial
variable {K : Type*} [Field K] {a e k : ℕ}

namespace Binary
open Polynomial
variable (r : PowerSeries K) (a : ℕ) (T : Submodule K (Binary K))

def divide (L : Binary K) : Submodule K (Binary K) :=
  T.comap (LinearMap.mulLeft K L)

theorem mem_divide (L q : Binary K) : q ∈ divide T L ↔ L*q ∈ T := Iff.rfl

theorem regular_iff :
    divide T (C PowerSeries.X) = ⊥ ↔ Detects T := by
  constructor
  · intro h q d z
    obtain ⟨p,rfl⟩ := (C_dvd_iff_dvd_coeff _ _).mpr z
    have e : p ∈ divide T (C PowerSeries.X) := d
    rw [h] at e
    rw [show p = 0 from e,mul_zero]
  intro g
  apply le_bot_iff.mp
  intro p b
  have d := g _ ((mem_divide _ _ _).mp b) ((C_dvd_iff_dvd_coeff _ _).mp (dvd_mul_right _ _))
  exact (mul_eq_zero.mp d).resolve_left (C_ne_zero.mpr PowerSeries.X_ne_zero)

theorem distinction (S : Submodule K (Binary K)) (h : divide T (C PowerSeries.X) = ⊥)
    (v : divide S (X-C r) ≤ T) : Polar r S (T.map evaluate) :=
  ((regular_iff _).mp h).polar (fun q g => v ((mem_divide _ _ q).mpr g))

theorem divide_mono {U : Submodule K (Binary K)} (h : U ≤ T) (p : Binary K) :
    divide U p ≤ divide T p := Submodule.comap_mono h

end Binary

end
end EPI.MovingZero
