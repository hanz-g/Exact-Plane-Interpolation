import EPI.FastSmoothSplit

/-! After any nonsingular binary coordinate change, each linear factor has nonzero polar at each of its finite roots, and that root determines its parameter. -/
namespace EPI.Incidence.Coble.FastSmooth
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup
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
variable {m : ℕ} {D : Fin (m+1) → H n K} {E : Fin (m+1) → H n L}
variable {t : K} {k : Fin n}
variable {x₀ : Point K} {r₀ w₁ : Levels → R K} {y₀ : Fin 2 → K}
variable {A₀ B₀ C₀ D₀ k₀ k₁ : K} {q₀ Q₀ : Bin K}

def strand (u v w y p : K) : Bin K :=
  C (w-p*u) * X 0 + C (y-p*v) * X 1

theorem strand_value (u v w y p a b : K) :
    atPair a b (strand u v w y p) = w*a + y*b - p*(u*a+v*b) := by
  simp [strand]
  ring

theorem strand_polar (u v w y p a b : K) :
    atPair a b (pderiv 0 (strand u v w y p)) = w-p*u := by
  simp [strand]

theorem root_unit (h : A₀ * D₀ - B₀ * C₀ ≠ 0)
    (p : atPair t 1 (strand A₀ B₀ C₀ D₀ a) = 0) : A₀*t+B₀ ≠ 0 := by
  rw [strand_value,mul_one,mul_one] at p
  intro q
  apply h
  linear_combination A₀ * p + (A₀*a-C₀) * q

theorem strand_unique (h : A₀ * D₀ - B₀ * C₀ ≠ 0)
    (p : atPair t 1 (strand A₀ B₀ C₀ D₀ a) = 0)
    (q : atPair t 1 (strand A₀ B₀ C₀ D₀ b) = 0) : a = b := by
  apply mul_right_cancel₀ (root_unit h p)
  rw [strand_value,mul_one,mul_one] at p q
  exact (sub_eq_zero.mp p).symm.trans (sub_eq_zero.mp q)

theorem strand_simple (h : A₀ * D₀ - B₀ * C₀ ≠ 0) :
    SimpleFinite (strand A₀ B₀ C₀ D₀ a) := by
  intro t p
  rw [strand_value,mul_one,mul_one] at p
  rw [strand_polar]
  intro q
  apply h
  linear_combination A₀ * p - (A₀*t+B₀) * q

end
end EPI.Incidence.Coble.FastSmooth
