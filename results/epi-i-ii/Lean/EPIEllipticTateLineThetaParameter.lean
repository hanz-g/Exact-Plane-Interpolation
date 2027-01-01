import EPIEllipticTateLineThetaSimpleRoot

/-! The germ of the degree-one theta section at its designated point is a parameter. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}

open PowerSeries
local notation "P₀" => PowerSeries K

variable [CharZero K] {s : ℤ}

open Finset


omit [CharZero K] [CompleteSpace K] [IsUltrametricDist K] in
theorem divides_parameter {T : P₀} (h : constantCoeff T = 0) (w : coeff 1 T ≠ 0) :
    T ∣ X := by
  obtain ⟨U,rfl⟩ := X_dvd_iff.mpr h
  have hU : IsUnit U := by
    apply isUnit_iff_constantCoeff.mpr
    rw [isUnit_iff_ne_zero]
    intro e
    exact w (by rw [coeff_one_mul,e,constantCoeff_X];simp)
  exact ⟨↑(hU.unit⁻¹),by rw [mul_assoc,hU.mul_val_inv,mul_one]⟩

theorem theta_parameter (hq : ‖(q : K)‖ < 1) (p : Kˣ) {s : ℤ} (hs : s ≠ 0) :
    taylor s p (single q (-p⁻¹)).val ∣ X := by
  apply divides_parameter _ (tangent_nonzero hq p hs)
  rw [constant_taylor hq (by decide),block_zero hq]

theorem theta_germ (hq : ‖(q : K)‖ < 1) (p : Kˣ) (s : ℤ) :
    (canonical hq p s).sys.has (-p⁻¹) 1 (theta q p,taylor s p (single q (-p⁻¹)).val) :=
  ⟨by decide,single q (-p⁻¹),theta_value hq p,rfl⟩

end
end EPI.Elliptic.TateLine
