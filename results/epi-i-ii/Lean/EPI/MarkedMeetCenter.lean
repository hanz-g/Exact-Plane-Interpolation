import EPI.MarkedMeetFactor

/-! At the line direction on the first exceptional divisor the two central chart equations are a unit times each coordinate. -/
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

theorem unit_at_line [CharZero K] (h : Nodal x₀ j) :
    eval 0 (strict (0,0) 1 2 j) ≠ 0 := by
  rw [first_cone h (show (0 : Fin 2 → K) 0 = 0 from rfl)]
  exact fun t => origin_avoids_line h (ray_ne _ _) t rfl

set_option maxRecDepth 7500 in
theorem line_center (h : Nodal x₀ j) :
    strict (0,0) 1 23 (X 0 * j^11) = X 1 * strict (0,0) 1 2 j ^ 11 := by
  have b : X (0 : Fin 2) ∈ markedIdeal ((0:K),0) ^ 1 :=
    mem_one.mpr (by rw [eval_X];rfl)
  have c : j^11 ∈ markedIdeal ((0:K),0) ^ (2*11) := by
    rw [pow_mul]
    exact Ideal.pow_mem_pow h.order.1 _
  have t := strict_product 1 b c
  rw [strict_power 1 h.order.1,line_pull] at t
  exact t

theorem center_cross [CharZero K] (h : Nodal x₀ j)
    (l : Linked (standard K) (strict (0,0) 1 23 (X 0 * j^11)) q₁)
    (b : Linked (standard K) (strict (0,0) 1 1 j) q₂) :
    ∃ Z, At (standard K) 0 Z ∧ eval Z q₁ = 0 ∧ eval Z q₂ = 0 ∧
      ¬ FastSmooth.Tangent Z q₁ q₂ := by
  rw [line_center h] at l
  rw [strict_lower (m:=1) 1 h.order.1] at b
  have t := unit_at_line h
  refine lift_cross l b ?_ ?_ (pow_ne_zero 11 t) t ?_ ?_
  · simp
  · simp
  · intro v
    simp [diff_mul,diff_x]
  · intro v
    simp [diff_mul,diff_x]

end
end EPI.Incidence.Coble.MarkedMeet
