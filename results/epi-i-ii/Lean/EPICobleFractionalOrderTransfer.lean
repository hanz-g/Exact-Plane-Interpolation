import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic.Ring

/-! Two integral lattices in a Laurent coefficient field, compared by
one exact scalar monomial with a unit. This includes zero coefficients
and does not assume either input is already a power series. -/
noncomputable section
namespace EPI.CobleFractionalOrderTransfer
set_option autoImplicit false
universe u v

def FractionalAtLeast {R : Type u} [CommRing R] {F : Type v} [Field F]
    (ι : R →+* F) (x : R) (r : ℕ) (b : F) : Prop :=
  ∃ c : R, b = ι x ^ r * ι c

theorem fractionalAtLeast_iff_of_exact_signed_shift
    {R : Type u} [CommRing R] {F : Type v} [Field F]
    (ι : R →+* F) (x : R) (hx : ι x ≠ 0) (ε : Rˣ)
    (n : ℤ) (b d : F) (h : b = (ι x)^n * ι (ε : R) * d) :
    FractionalAtLeast ι x n.toNat b ↔ FractionalAtLeast ι x (-n).toNat d := by
  let q := ι x
  let r := n.toNat
  let s := (-n).toNat
  let e := ι (ε : R)
  let e' := ι (↑ε⁻¹ : R)
  have hInt : n + (s : ℤ) = (r : ℤ) := by
    dsimp only [r,s]
    omega
  have hPower : q^n * q^s = q^r := by
    rw [← zpow_natCast q s, ← zpow_natCast q r, ← zpow_add₀ hx, hInt]
  have hInv : e * e' = 1 := by
    change ι (ε : R) * ι (↑ε⁻¹ : R) = 1
    rw [← map_mul, Units.mul_inv, map_one]
  have he : e ≠ 0 := (ε.isUnit.map ι).ne_zero
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨(↑ε⁻¹ : R)*c, ?_⟩
    apply mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero n hx) he)
    calc
      q^n*e*d = b := h.symm
      _ = q^r*ι c := hc
      _ = (q^n*q^s)*(e*e')*ι c := by rw [hPower,hInv,mul_one]
      _ = (q^n*e)*(q^s*ι ((↑ε⁻¹ : R)*c)) := by
        rw [map_mul]
        change (q^n*q^s)*(e*e')*ι c = (q^n*e)*(q^s*(e'*ι c))
        ring
  · rintro ⟨c,hc⟩
    refine ⟨(ε : R)*c, ?_⟩
    calc
      b = q^n*e*d := h
      _ = q^n*e*(q^s*ι c) := congrArg (fun z : F => q^n*e*z) hc
      _ = (q^n*q^s)*ι ((ε : R)*c) := by
        rw [map_mul]
        change q^n*e*(q^s*ι c) = (q^n*q^s)*(e*ι c)
        ring
      _ = q^r*ι ((ε : R)*c) := congrArg (fun z : F => z*ι ((ε : R)*c)) hPower

end EPI.CobleFractionalOrderTransfer
