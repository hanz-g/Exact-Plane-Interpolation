import EPI.ConicLift
import EPI.PolarVectors

/-! Common data for the two odd degenerations. Only the lowest residual
orders and the two conics enter the induction. X and Y are fixed axes. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar
variable {e : ℕ}

def degree (e m : ℕ) := e+2+m*2

theorem height_eq (e m : ℕ) : height e m+1 = degree e m := by
  unfold height degree
  omega

theorem degree_succ (e m : ℕ) : degree e (m+1) = degree e m + 2 := by
  unfold degree
  omega

structure Seed (K : Type*) [Field K] (e : ℕ) where
  a : K → K × K
  b : K → K × K
  c : K → K × K
  d : K → K × K
  X : R K
  Y : R K
  L : K → R K
  M : K → R K
  unit : K → K
  phi : R K
  base : ℕ → K → R K
  left : Family L
  right : Family M
  regular : Regular unit
  nonzero : unit 0 ≠ 0
  first : ∀ᶠ t in cofinite, Pencil (a t) (b t) (c t) (d t) (X*Y) (L t)
  second : ∀ᶠ t in cofinite, Pencil (a t) (b t) (c t) (d t)
    (X^2+C (t*unit t)*Y^2) (M t)
  at_base : ∀ j ≤ degree e 0, Family (base j) ∧
    ∀ᶠ t in cofinite, Lift (a t) (b t) (c t) (d t) e 0
      (X^j*Y^(degree e 0-j)) (base j t)
  initial : X^2*base 0 0 + M 0*Y^(e+2) - (X*Y*base 1 0 + L 0*(X*Y^(e+1))) =
    phi * X^e

namespace Seed
variable (s : Seed K e)

def delta (t : K) : R K := C (t*s.unit t)
def A := s.X*s.Y
def B (t : K) := s.X^2+s.delta t*s.Y^2
def mono (m j : ℕ) := s.X^j*s.Y^(degree e m-j)
def scaled (m j : ℕ) (t : K) := s.delta t^(m-j)*s.mono m j
def limit (m j : ℕ) := s.phi * (s.X^(degree e m-4-j) * s.Y^j)

theorem delta_zero : s.delta 0 = 0 := by simp [delta]

theorem delta_regular : Family s.delta :=
  Family.alg (A:=R K) ((param K).mul s.regular)

theorem B_regular : Family s.B :=
  (Family.fixed _).add (s.delta_regular.mul (Family.fixed _))

theorem scaled_regular (m j : ℕ) : Family (s.scaled m j) :=
  (s.delta_regular.pow _).mul (Family.fixed _)

def Good (m j : ℕ) : Prop :=
  ∃ y : K → R K, Family y ∧
    (∀ᶠ t in cofinite, Lift (s.a t) (s.b t) (s.c t) (s.d t) e m (s.scaled m j t) (y t)) ∧
    (j < m → y 0 = s.limit m j)

end Seed

end
end EPI.Quartet.Conic
