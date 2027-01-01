import EPI.FastSmoothOldRestriction

/-! Absorb the degree and order shifts at a finite branch into a single nonzero change of the second binary coordinate. -/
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
variable {w₂ g₂ : Levels → R L} {g₁ : Levels → R K}
variable {old moved : Ten → L × L} {S : Fin 3 → L}
variable {i₀ : Fin 2} {p₁ : K × K} {w₀ v₀ : Fin 2 → K}
variable {t₁ : Deformation π}
variable {k₁₀ : Ten}
variable {j₀ : Levels}
variable {s₀ : Data K} {s₁ : Data L} {i : Fin 2}
variable {H₀ : Bin K} {Y₀ : Fin 2 → Bin K}
variable {a₀ : Fin 9} {b₀ : Bool} {Y₁ : Bool → Fin 2 → Bin K}
open FastCurve
variable {α : Pairs}

theorem weights (d : ℕ) (a s u v x y : K) (p : 0 < d) (b : s ≠ 0) (c : v ≠ 0)
    (l : v ^ (6*d+1-(2*d-1)) * (s^(2*d-1) * x) = a * u^(2*d-1) * y) :
    v^2 * u * x = a * s * y * (u^2 / (v^4*s^2)) ^ d := by
  have t (z : K) : (z ^ 2) ^ d = z ^ (2*d-1) * z := by
    rw [← pow_mul,← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [div_pow,mul_pow,t,t,← mul_div_assoc,eq_div_iff (by positivity)]
  rw [show 6*d+1-(2*d-1) = 4*d+2 by omega,pow_add,pow_mul] at l
  linear_combination s*u * l

theorem old_value (l : Planar x₀ d q q₀) (h : 0 < d)
    (o : q ∈ markedIdeal p ^ (2*d-1)) (k : Factors x₀ p H₀ Y₀)
    (b : Cusp.finite x₀ = H₀ * Q₀) (v : H₀ ≠ 0) (r : eval z H₀ = 0)
    (u : branchRay Y₀ z = t • ray i (w₀ 1)) (n : t ≠ 0) (w : w₀ 0 = 0)
    (a : eval z (Image.V x₀ 0) ≠ 0) :
    eval z (Image.V x₀ 0)^2 * eval z Q₀ * eval w₀ (strict p i (2*d-1) q) =
      eval z (axis K) * t * eval z q₀ *
      (eval z Q₀^2 / (eval z (Image.V x₀ 0)^4*t^2))^d := by
  apply weights d _ _ _ _ _ _ h n a
  have y := trace_value Y₀ x₀ (6*d+1) o r
  have e : (top (2*d-1) (shift p q)).IsHomogeneous (2*d-1) :=
    homogeneousComponent_isHomogeneous _ _
  rw [old_restriction l h o k b v,map_mul,map_mul,map_pow,u,e.eval_smul] at y
  rw [exceptional_value i o w]
  exact y.symm

end
end EPI.Incidence.Coble.FastSmooth
