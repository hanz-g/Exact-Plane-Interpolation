import EPI.FastSmoothFamily

/-! Normalize the pair (j,h) by any nonzero scalar. At a singular point one obtains both a normalized polar equation and the vanishing of every minor with the gradient of j. -/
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

structure Scaled (u : Fin n → K) (f : H n K) (D : Fin (m+1) → H n K)
    (t a b : K) : Prop where
  root : atPair a b (fiberAt u D) = 0
  gradient : ∀ k, t * atPair a b (along u D k) +
    eval u (pderiv k f) * atPair a b (pderiv 0 (fiberAt u D)) = 0

theorem root (p : eval u (stack f (t*b) D) = 0) (r : eval u f = t*a) (z : t ≠ 0) :
    atPair a b (fiberAt u D) = 0 := by
  rw [stack_value,r,Bridge.pair_scale (fiber_degree ..)] at p
  exact (mul_eq_zero.mp p).resolve_left (pow_ne_zero _ z)

theorem scaled (d : 0 < m) (p : Singular u (stack f (t*b) D))
    (r : eval u f = t*a) (z : t ≠ 0) : Scaled u f D t a b := by
  refine ⟨root p.1 r z,fun k => ?_⟩
  have e := p.2 k
  rw [stack_partial,r,Bridge.pair_scale (show (along u D k).IsHomogeneous m from poly_hom _),Bridge.pair_scale (fiber_degree u D).pderiv] at e
  have y : t ^ m = t ^ (m-1) * t := by rw [← pow_succ,Nat.sub_add_cancel d]
  rw [y] at e
  apply mul_left_cancel₀ (pow_ne_zero (m-1) z)
  rw [mul_zero,← e]
  ring

theorem Scaled.minor (p : Scaled u f D t a b) (z : t ≠ 0) (k l : Fin n) :
    atPair a b (along u D k) * eval u (pderiv l f) =
      atPair a b (along u D l) * eval u (pderiv k f) := by
  apply mul_left_cancel₀ z
  linear_combination eval u (pderiv l f) * p.gradient k - eval u (pderiv k f) * p.gradient l

end
end EPI.Incidence.Coble.FastSmooth
