import EPI.PlaneToRuled
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Unconditional plane conclusions. A fixed algebraic closure is
sufficient for the proof of the numerical upper bound. The open-set
result is stated over every characteristic-zero field. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
open EPI.Sextic EPIShared.ActualAtSitesMatrix BiranII Module
set_option maxRecDepth 65536
variable {d m : ℕ}

abbrev Ω := AlgebraicClosure ℚ

theorem double_upper :
    genericDim (fun _ : Fin 10 => 4214) 13327 ≤ 1078 :=
  (to_polynomial Ω (d := 13326) (m := 4214) (by unfold Strip; decide +kernel)).trans_eq
    (twice_dimension Ω)

theorem zero_upper (a : Strip d m) (hh : h d m = 0) :
    genericDim (fun _ : Fin 10 => m) (d+1) ≤ (χ d m).toNat :=
  (to_translated Ω a).trans (translated_bound Ω a hh)

theorem ten_lower (d m : ℕ) :
    (χ d m).toNat ≤ genericDim (fun _ : Fin 10 => m) (d+1) := by
  simpa only [χ_pospart,jetLength,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] using expected_le (d+1) (fun _ : Fin 10 => m)

theorem double_dimension :
    genericDim (fun _ : Fin 10 => 4214) 13327 = 1078 :=
  le_antisymm double_upper (by
    have h := ten_lower 13326 4214
    rw [show (χ (↑(13326 : ℕ)) (↑(4214 : ℕ))).toNat = 1078 by decide] at h
    exact h)

theorem height_zero_dimension (a : Strip d m) (hh : h d m = 0) :
    genericDim (fun _ : Fin 10 => m) (d+1) = (χ d m).toNat :=
  le_antisymm (zero_upper a hh) (ten_lower _ _)

theorem double_numbers :
    tri 13327 = 88811128 ∧ 10*tri 4214 = 88810050 ∧
      genericRank (fun _ : Fin 10 => 4214) 13327 = 88810050 := by
  have a : tri 13327 = 88811128 := by
    have e := tri_formula 13327
    omega
  have b : 10*tri 4214 = 88810050 := by
    have e := tri_formula 4214
    omega
  have z := double_dimension
  rw [genericDim,a] at z
  exact ⟨a,b,by omega⟩

variable (K : Type*) [Field K] [CharZero K]

theorem double_generic : genericExact K (fun _ : Fin 10 => 4214) 13327 :=
  exact_of_bound K (D := 13326) double_upper (by decide)

theorem height_zero_generic (a : Strip d m) (hh : h d m = 0) :
    genericExact K (fun _ : Fin 10 => m) (d+1) :=
  exact_of_bound K (zero_upper a hh) le_rfl

end
end EPI.Roster.Direct
