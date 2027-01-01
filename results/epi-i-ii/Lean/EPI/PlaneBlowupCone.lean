import EPI.PlaneBlowupSlice

/-! The value and angular derivative on the exceptional divisor are those of the tangent cone. Euler recovers the remaining derivative, even in positive characteristic. -/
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

theorem fixed_self (h : w₀ 0 = 0) : fixed 0 0 (w₀ 1) = w₀ := by
  funext k
  fin_cases k <;> simp [fixed,h]

theorem exceptional_value (i : Fin 2) (b : q ∈ markedIdeal p ^ m) (h : w₀ 0 = 0) :
    eval w₀ (strict p i m q) = eval (ray i (w₀ 1)) (top m (shift p q)) := by
  have r := congrArg (eval w₀) (restrict_strict i b)
  rw [restrict_value,restrict_value,fixed_self h] at r
  exact r

theorem exceptional_partial (i : Fin 2) (b : q ∈ markedIdeal p ^ m) (h : w₀ 0 = 0) :
    eval w₀ (pderiv 1 (strict p i m q)) =
      eval (ray i (w₀ 1)) (pderiv i.rev (top m (shift p q))) := by
  have r := congrArg (fun f => eval w₀ (pderiv 1 f)) (restrict_strict i b)
  rw [restrict_partial,restrict_partial,restrict_value,restrict_value,fixed_self h] at r
  exact r

theorem cone_critical (k : q.IsHomogeneous m) (v : eval (ray i t₀) q = 0)
    (d : eval (ray i t₀) (pderiv i.rev q) = 0) : Critical (ray i t₀) q := by
  have g := diff_euler k (ray i t₀)
  rw [v,mul_zero] at g
  change (∑ j : Fin 2, ray i t₀ j * eval (ray i t₀) (pderiv j q)) = 0 at g
  rw [Fin.sum_univ_two] at g
  intro a
  fin_cases i <;> fin_cases a <;>simp [ray] at d g ⊢ <;>simp_all

theorem exceptional_critical (b : q ∈ markedIdeal p ^ m) (h : w₀ 0 = 0)
    (s : Singular w₀ (strict p i m q)) : Critical (ray i (w₀ 1)) (top m (shift p q)) :=
  cone_critical (homogeneousComponent_isHomogeneous _ _)
    ((exceptional_value i b h).symm.trans s.1)
    ((exceptional_partial i b h).symm.trans (s.2 1))

end
end EPI.Incidence.Coble.PlaneBlowup
