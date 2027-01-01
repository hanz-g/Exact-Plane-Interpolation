import EPI.SeamNormalBaseDiagonal

/-! Pointwise inverse identities written without fractions for descent to reduced coordinate rings. -/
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

variable {Q : Quartics (point e)}
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.FastContacts
variable {r : Patch}
variable {s : PatchIndex}

theorem forward_point [CharZero K] [IsAlgClosed K] (Q : Quartics (point e))
    (l : Equation (point e) F) (h : ¬ avoid e s z) (m : Match e (PlaneBlowup.ray i a) s z) :
    eval z (curve e F s) = 0 ∧ eval z (diagonal Q s i) ≠ 0 ∧
    eval z (diagonal Q s i)*a = eval z (opposite Q s i) := by
  have g := match_read Q (ray_ne i a) h m
  refine ⟨m.on_curve l (ray_ne _ _),(g.diag i).mpr (by rw [ray_eq];exact one_ne_zero),?_⟩
  have t := g.read i i.rev
  rw [ray_eq,ray_rev,mul_one] at t
  exact t.symm

theorem point_iff [CharZero K] [IsAlgClosed K] (Q : Quartics (point e))
    (l : Equation (point e) F) (h : ¬ avoid e s z) (i : Fin 2) (a : K) :
    (eval z (curve e F s) = 0 ∧ eval z (diagonal Q s i) ≠ 0 ∧
      eval z (diagonal Q s i)*a = eval z (opposite Q s i)) ↔
    (eval (PlaneBlowup.ray i a) (denominator e s) ≠ 0 ∧ ∀ k,
      eval (PlaneBlowup.ray i a) (components e s k) =
        eval (PlaneBlowup.ray i a) (denominator e s) * z k) := by
  rw [← fractions e s (ray_ne i a)]
  exact ⟨fun v => inverse_point l h v.1 v.2.1 v.2.2, forward_point Q l h⟩
end
end EPI.Incidence.Coble.NormalBase
