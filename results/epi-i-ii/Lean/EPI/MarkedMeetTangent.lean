import EPI.MarkedMeetRadius

/-! The dependence of two differential rows pulls back through a blowup off the exceptional locus. -/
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

theorem minor (d : FastSmooth.Tangent u f r) (v w : Fin n → K) :
    Image.diff u r v * Image.diff u f w = Image.diff u r w * Image.diff u f v := by
  simp only [Image.diff,LinearMap.coe_mk,AddHom.coe_mk,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  linear_combination v b * w a * d b a

theorem pull_tangent (b : q ∈ markedIdeal p ^ m) (c : j ∈ markedIdeal p ^ n)
    (r : z 0 ≠ 0) (u : eval z (strict p i m q) = 0) (v : eval z (strict p i n j) = 0)
    (h : FastSmooth.Tangent (source p i z) q j) :
    FastSmooth.Tangent z (strict p i m q) (strict p i n j) := by
  intro k l
  have y := minor h (push i z (Pi.single k 1)) (push i z (Pi.single l 1))
  simp only [strict_diff i _ _ b u,strict_diff i _ _ c v,diff_at_basis] at y
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n r) (pow_ne_zero m r))
  linear_combination y

theorem scaled_tangent (h : FastSmooth.Tangent z q j) (a : K) :
    FastSmooth.Tangent z q (C a * j) := by
  intro k l
  simp only [pderiv_mul,pderiv_C,zero_mul,zero_add,map_mul,eval_C,mul_assoc,h k l]

end
end EPI.Incidence.Coble.MarkedMeet
