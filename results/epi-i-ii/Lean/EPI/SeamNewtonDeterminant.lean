import EPI.SeamNewtonFormula

/-! The determinant open is exactly the open where the chosen column is complementary to the slow direction. -/
namespace EPI.Incidence.Coble.NewtonFrame
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame
open Polynomial Bridge
variable {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {f : ι → A} {g : ι → K}
variable {p : Polynomial K} {a b c d : K} {e : FieldOfDefinition →+* K}
variable {m n : ℕ}

variable {h : Fin 11 → K} {F : Polynomial A}

open EPI.Incidence.Coble.FastContacts
variable {x y l r : K} {M : Frame K} {v : Fin (11+1) → K}

theorem formula_det (f : Fin 11 → A) (v : Fin (11+1) → A) (x y l r : A) :
    (Formula f v x y l r).det = slope f (along v x y l r) *
      divisor f (along v x y l r) * (l*x+r*y) := by
  simp only [Formula,Matrix2.det]
  ring

theorem nonsingular [CharZero K] (q : ReadsFast e v M)
    (p : ∀ u v, l*u+r*v = 0 ↔ M.left u v = 0) :
    (Formula (parameters (point e)) v x y l r).det ≠ 0 ↔ l*x+r*y ≠ 0 := by
  constructor
  · intro d h
    exact d (by rw [formula_det,h,mul_zero])
  exact fun h => (formula_multiple q p h).det

theorem as_frame [CharZero K] (q : ReadsFast e v M)
    (p : ∀ u v, l*u+r*v = 0 ↔ M.left u v = 0)
    (h : (Formula (parameters (point e)) v x y l r).det ≠ 0) :
    Multiple (Formula (parameters (point e)) v x y l r) M :=
  formula_multiple q p ((nonsingular q p).mp h)
end
end EPI.Incidence.Coble.NewtonFrame
