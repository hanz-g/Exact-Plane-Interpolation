import EPI.PlaneBlowupCone

/-! A simple point or a node with invertible Hessian is resolved in both charts. The cone derivative at a double point is exactly the Hessian applied to its direction. -/
namespace EPI.Incidence.Coble.PlaneBlowup
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}
variable {i a : Fin 2} {m : ℕ} {P₀ : Bin A} {b : A}
variable {w₀ v₀ : Fin 2 → K} {t₀ : K}

theorem zero_value (w : Fin 2 → K) (q : R K) : eval w (top 0 q) = eval 0 q := by
  rw [top,homogeneousComponent_zero,eval_zero]
  change eval w (C (constantCoeff q)) = _
  rw [eval_C]

theorem linear_value (w : Fin 2 → K) (q : R K) :
    eval w (top 1 q) = Image.diff 0 q w := by
  have h := radial_value q 0 w
  rw [zero_value,direction_at] at h
  simpa using h.symm

theorem linear_gradient (p : K × K) (w : Fin 2 → K) (i : Fin 2) (q : R K) :
    eval w (pderiv i (top 1 (shift p q))) = eval (markCoordinate p) (pderiv i q) := by
  rw [← top_deriv _ _ 0,zero_value,shift_partial,shift_value,zero_add]

theorem quadratic_gradient (p : K × K) (w : Fin 2 → K) (i : Fin 2) (q : R K) :
    eval w (pderiv i (top 2 (shift p q))) = Image.diff (markCoordinate p) (pderiv i q) w := by
  rw [← top_deriv _ _ 1,linear_value,shift_partial,shift_diff,zero_add]

theorem simple (l : ExactOrder p q 1) (i : Fin 2) (h : w₀ 0 = 0) :
    ¬ Singular w₀ (strict p i 1 q) := by
  intro d
  apply l.2
  refine mem_two.mpr ⟨mem_one.mp l.1,fun a => ?_⟩
  exact (linear_gradient p _ a q).symm.trans (exceptional_critical l.1 h d a)

theorem node (l : q ∈ markedIdeal p ^ 2) (c : Nondeg (markCoordinate p) q)
    (i : Fin 2) (h : w₀ 0 = 0) : ¬ Singular w₀ (strict p i 2 q) := by
  intro d
  refine ray_ne i (w₀ 1) (c _ fun a => ?_)
  exact (quadratic_gradient p _ a q).symm.trans (exceptional_critical l h d a)

end
end EPI.Incidence.Coble.PlaneBlowup
