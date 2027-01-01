import EPI.PlaneBlowupResult

/-! A binary form of arbitrary positive degree with polynomial coefficients, evaluated at (j,h). Its two-variable fiber at a point and the derivative with respect to the coefficients are kept separate. -/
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

def stack (f : H n K) (t : K) (D : Fin (m+1) → H n K) :=
  atPair f (C t) (Seam.polynomial D)

def fiberAt (u : Fin n → K) (D : Fin (m+1) → H n K) :=
  Seam.polynomial (fun i => eval u (D i))

def along (u : Fin n → K) (D : Fin (m+1) → H n K) (k : Fin n) :=
  Seam.polynomial (fun i => eval u (pderiv k (D i)))

theorem stack_value (f : H n K) (t : K) (D : Fin (m+1) → H n K) (u : Fin n → K) :
    eval u (stack f t D) = atPair (eval u f) t (fiberAt u D) := by
  simp only [stack,fiberAt,eval_poly,map_sum,map_mul,map_pow,eval_C]

theorem fiber_degree (u : Fin n → K) (D : Fin (m+1) → H n K) :
    (fiberAt u D).IsHomogeneous m := poly_hom _

theorem fiber_lead (u : Fin n → K) (D : Fin (m+1) → H n K) :
    atPair 1 0 (fiberAt u D) = eval u (D 0) := leading _

theorem along_lead (u : Fin n → K) (D : Fin (m+1) → H n K) (k : Fin n) :
    atPair 1 0 (along u D k) = eval u (pderiv k (D 0)) := leading _

theorem binary_prime (a b : K) (w : Fin (m+1) → K) :
    atPair a b (pderiv 0 (Seam.polynomial w)) =
      ∑ i, w i * (i.rev.val : K) * a ^ (i.rev.val-1) * b ^ i.val := by
  simp only [Seam.polynomial,binary_monomial,map_sum,pderiv_mul,pderiv_C,pderiv_pow,
    pderiv_X_self,pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),zero_mul,mul_zero,mul_one,
    add_zero,zero_add,map_mul,pair_const,map_natCast,map_pow,pair_left,pair_right,mul_assoc]

theorem stack_partial (f : H n K) (t : K) (D : Fin (m+1) → H n K) (u : Fin n → K) (k : Fin n) :
    eval u (pderiv k (stack f t D)) = atPair (eval u f) t (along u D k) +
      eval u (pderiv k f) * atPair (eval u f) t (pderiv 0 (fiberAt u D)) := by
  rw [stack,eval_poly,along,eval_poly,fiberAt,binary_prime,mul_sum,← sum_add_distrib]
  simp only [map_sum,pderiv_mul,pderiv_pow,pderiv_C,mul_zero,add_zero,map_add,map_mul,
    map_natCast,map_pow,eval_C]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem leading_prime (u : Fin n → K) (D : Fin (m+1) → H n K) :
    atPair 1 0 (pderiv 0 (fiberAt u D)) = m * eval u (D 0) := by
  rw [fiberAt,binary_prime,sum_eq_single 0]
  · simp [mul_comm]
  · intro i _ k
    rw [zero_pow (by simpa using k : i.val ≠ 0),mul_zero]
  exact fun k => (k (mem_univ _)).elim

end
end EPI.Incidence.Coble.FastSmooth
