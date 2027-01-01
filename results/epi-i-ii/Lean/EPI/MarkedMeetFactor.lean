import EPI.MarkedMeetLift

/-! Multiplication and lowering the prescribed multiplicity in polynomial blowup charts. -/
namespace EPI.Incidence.Coble.MarkedMeet
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
open EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {m : ℕ} {w₀ : Fin 2 → K} {Z₀ : Fin 2 → L}
variable {ζ ξ : Fin 2 → PowerSeries K} {Q : MvPolynomial (Fin n) (PowerSeries K)}
variable {y₁ y₂ : Fin n → PowerSeries K}
open EPI.Incidence.Implicit

variable {Q₁ Q₂ : MvPolynomial (Fin 2) (PowerSeries K)}
variable {q₁ q₂ : R (Geometric K)}
variable {x₀ : Point K} {i : Fin 2} {v₀ : Ten → L × L}

theorem strict_product (i : Fin 2) (b : q ∈ markedIdeal p ^ m) (d : j ∈ markedIdeal p ^ n) :
    strict p i (m+n) (q*j) = strict p i m q * strict p i n j := by
  have y : q*j ∈ markedIdeal p ^ (m+n) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul b d
  apply mul_left_cancel₀ (pow_ne_zero (m+n) (X_ne_zero 0 : (X 0 : R K) ≠ 0))
  rw [← strict_factor i y,map_mul,strict_factor i b,strict_factor i d,pow_add]
  ring

theorem strict_power (i : Fin 2) (b : q ∈ markedIdeal p ^ m) (n : ℕ) :
    strict p i (m*n) (q^n) = strict p i m q ^ n := by
  have y : q^n ∈ markedIdeal p ^ (m*n) := by
    rw [pow_mul]
    exact Ideal.pow_mem_pow b _
  apply mul_left_cancel₀ (pow_ne_zero (m*n) (X_ne_zero 0 : (X 0 : R K) ≠ 0))
  rw [← strict_factor i y,map_pow,strict_factor i b,pow_mul,mul_pow]

theorem strict_lower (i : Fin 2) (b : q ∈ markedIdeal p ^ (m+1)) :
    strict p i m q = X 0 * strict p i (m+1) q := by
  have y : q ∈ markedIdeal p ^ m := Ideal.pow_le_pow_right (Nat.le_succ m) b
  apply mul_left_cancel₀ (pow_ne_zero m (X_ne_zero 0 : (X 0 : R K) ≠ 0))
  rw [← strict_factor i y,strict_factor i b,pow_succ,mul_assoc]

theorem strict_scale (i : Fin 2) (b : q ∈ markedIdeal p ^ m) (a : K) :
    strict p i m (a • q) = C a * strict p i m q := by
  have t := strict_product i (p:=p) (m:=0) (q:=C a) (by simp) b
  rw [zero_add,strict_zero,blow_C] at t
  rw [← smul_eq_C_mul] at t
  exact t

end
end EPI.Incidence.Coble.MarkedMeet
