import EPI.SeamProductResult

/-! Two global quartic inverse pairs and their actual first derivatives on the twenty branches. -/
namespace EPI.Incidence.Coble.NormalBase
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Image
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.FastSmooth EPI.Incidence.Coble.PlaneBlowup
variable {K : Type*} [Field K] {e : FieldOfDefinition →+* K} {x : Point K}
variable {i k l : Fin 2} {u v z w : Fin 2 → K} {P B : Fin 3 → K}
variable {j : Ten} {n : Node} {b : Bool} {F : H 3 K} {p : K × K}
variable {f : H 2 K} {q : Fin 2 → H 3 K} {a c : K}

structure Quartics (x : Point K) where
  forms : Fin 2 → Fin 2 → H 3 K
  inv : ∀ i, Inverse x (conductor x * X i ^ 3) (forms i)

def quartics [CharZero K] (e : FieldOfDefinition →+* K) : Quartics (point e) where
  forms i := (Image.inverse (opens e) (point_solves e) _ (isHomogeneous_X_pow i 3)).choose
  inv i := (Image.inverse (opens e) (point_solves e) _ (isHomogeneous_X_pow i 3)).choose_spec

variable (Q : Quartics x)

theorem Quartics.restrict (i k : Fin 2) (u : Fin 2 → K) :
    eval (Image.atPair x u) (Q.forms i k) = eval u (conductor x)*u i^3*u k := by
  rw [← pull_at,(Q.inv i).equations,map_mul,map_mul,map_pow,eval_X,eval_X]

theorem Quartics.mark (i k : Fin 2) (n : Node) :
    eval (Image.mark x n) (Q.forms i k) = 0 := by
  rw [Image.mark,Q.restrict,conductor_at,zero_mul,zero_mul]

theorem Quartics.linear (i k : Fin 2) (b : Branch) :
    Image.diff (Image.atPair x (branch x b)) (Q.forms i k) (Image.velocity x b) =
      Image.diff (branch x b) (conductor x) (Image.run b) * branch x b i ^ 3 * branch x b k := by
  rw [Image.velocity,← follows,(Q.inv i).equations,diff_mul,diff_mul,map_mul,
    conductor_at,map_pow,eval_X,eval_X]
  ring
end
end EPI.Incidence.Coble.NormalBase
