import EPI.FastSmoothSimple

/-! One two-by-two test on all branches. Removing a common scalar and scaling the binary ratio preserve the simple finite roots and the nonzero value in the pure second direction. -/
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

structure Comparison (D : Fin (m+1) → H n K) (u : Fin n → K)
    (r : Fin (m+1) → R K) (y : Fin 2 → K) (k l c : K) : Prop where
  coef : ∀ i, k * eval u (D i) = l * eval y (r i) * c ^ i.val

theorem Comparison.value {r : Fin (m+1) → R K}
    (l : Comparison D u r z k₀ k₁ t) (a b : K) :
    k₀ * atPair a b (fiberAt u D) = k₁ * atPair a (t*b) (fiberAt z r) := by
  rw [fiberAt,fiberAt,eval_poly,eval_poly,mul_sum,mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,← mul_assoc,l.coef,mul_pow]
  ring

structure SimpleRight (q : Bin K) : Prop where
  simple : SimpleFinite q
  right : atPair 0 1 q ≠ 0

theorem comparison_test [CharZero K] {D : Levels → H n K} (e : FieldOfDefinition →+* K)
    (s : Seed (point e) w₁ r₀) (l : Comparison D u r₀ z k₀ k₁ t)
    (a : eval z (axis K) ≠ 0) (b : k₁ ≠ 0) (c : t ≠ 0) :
    SimpleRight (fiberAt u D) := by
  have f (v w : K) := l.value v w
  simp only [split_change e s,pair_change] at f
  constructor
  · refine simple_test e (A₀:=eval z (axis K)) (B₀:=0)
      (C₀:=eval z (conic K)) (D₀:=eval z (axis K)*t)
      (by rw [zero_mul,sub_zero];exact mul_ne_zero a (mul_ne_zero a c)) b
      (k₀:=k₀) (fun i j => ?_)
    rw [f,zero_mul,add_zero,mul_assoc,add_comm (eval z (conic K)*i)]
  intro h
  have r := f 0 1
  rw [h,mul_zero,mul_zero,mul_zero,mul_one,add_zero] at r
  exact mul_ne_zero b (split_right e (mul_ne_zero a c)) r.symm

end
end EPI.Incidence.Coble.FastSmooth
