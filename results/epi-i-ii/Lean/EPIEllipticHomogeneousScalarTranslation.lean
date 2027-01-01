import EPIEllipticHomogeneousTranslations
import EPIEllipticScalarJetLift

/-! The scalar projection test translates the homogeneous numerator by the distinguished slope, including when the first argument vanishes. -/
namespace EPI.Elliptic.Homogeneous
noncomputable section
set_option autoImplicit false
open Finset
variable {S R : Type*} [CommRing S] [CommRing R] {n m : ℕ}

open EPI.Incidence.Coble.TwoWeights
variable {K : Type*} [Field K]
local notation "P₀" => PowerSeries K



theorem form_undo (v : Fin (n+1) → P₀) (φ : P₀ →+* R) (x y : R) :
    form φ v x y = form φ (shift 1 (-1) v) x (y+x) := by
  apply form_translated
  have s (w : Fin (n+1) → P₀) (c : P₀) :
      Scalar.binary (shift 1 c w) = Scalar.project 1 c w := by
    have h : Scalar.powerScale 1 w = w := by funext i;simp [Scalar.powerScale]
    simpa only [Scalar.tuple,h] using Scalar.tuple_poly 1 c w
  have k : Scalar.project 1 1 (shift 1 (-1) v) = Scalar.binary v := by
    have h (w : Fin (n+1) → P₀) : Scalar.powerScale 1 w = w := by
      ext i
      simp [Scalar.powerScale]
    rw [Scalar.project,h,s,Scalar.project,h,Polynomial.taylor_taylor,add_neg_cancel,
      Polynomial.taylor_zero]
  rw [Scalar.project_formula] at k
  simpa [form,Scalar.binary] using k.symm

theorem form_change_undo (l r b c : P₀) (v : Fin (n+1) → P₀) (φ : P₀ →+* R) (x y : R) :
    form φ (changeBasis l r (-b) (-c) v) x y =
      form φ (shift 1 (-1) v) (-(φ b*x + φ c*y)) ((φ l-φ b)*x + (φ r-φ c)*y) := by
  rw [form_change,form_undo]
  simp only [map_neg]
  congr 1 <;> ring

end
end EPI.Elliptic.Homogeneous
