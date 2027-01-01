import EPI.MarkedMeetResult

/-! Two-variable divided differences over any commutative base. Their residues are exactly the partial derivatives, even with varying coefficients. -/
namespace EPI.Incidence.Coble.NodeLocal
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge
open EPI.Incidence.Implicit
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ρ : A →+* K} {al : K →+* A}
variable {x y : Fin 2 → A} {z w : Fin 2 → K}
variable {F G : Bin A} {f g : Bin K} {a b c d : A} {I : Ideal A}

def rowAt (z : Fin 2 → K) (f : Bin K) (i : Fin 2) := eval z (pderiv i f)

def secant (ρ : A →+* K) (z : Fin 2 → K) (x y : Fin 2 → A)
    (F : Bin A) (D : Fin 2 → A) :=
  (∀ i, ρ (D i) = rowAt z (MvPolynomial.map ρ F) i) ∧
  eval y F - eval x F = D 0 * (y 0 - x 0) + D 1 * (y 1 - x 1)

theorem map_value (p : ρ ∘ x = z) (F : Bin A) :
    ρ (eval x F) = eval z (MvPolynomial.map ρ F) := by
  rw [MvPolynomial.map_eval,p]

theorem divided (p : ρ ∘ x = z) (q : ρ ∘ y = z) (F : Bin A) :
    ∃ D, secant ρ z x y F D := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0,fun i => by simp [rowAt],by simp⟩
  | add f g l r =>
    obtain ⟨D,t,u⟩ := l
    obtain ⟨E,k,v⟩ := r
    refine ⟨D+E,fun i => by simp [rowAt,show ∀ i, ρ (D i) = _ from t,
      show ∀ i, ρ (E i) = _ from k],?_⟩
    simp only [Pi.add_apply,map_add]
    linear_combination u + v
  | mul_X f j l =>
    obtain ⟨D,t,u⟩ := l
    refine ⟨fun i => D i * y j + eval x f * (if j=i then 1 else 0),fun i => ?_,?_⟩
    · simp only [map_add,map_mul,map_X,t,map_value p,
        show ρ (y j) = z j from congrFun q j]
      simp [rowAt,pderiv_X,Pi.single_apply,apply_ite (eval z),eq_comm]
      ring
    · rw [map_mul,map_mul,eval_X,eval_X]
      fin_cases j <;> simp <;>
        first | linear_combination y 0 * u | linear_combination y 1 * u

end
end EPI.Incidence.Coble.NodeLocal
