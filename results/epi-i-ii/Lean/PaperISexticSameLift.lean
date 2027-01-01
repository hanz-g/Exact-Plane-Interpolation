import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

namespace PaperISexticLift
/-- The same point in the characteristic-zero fibre can be chosen for every nonzero
residue minor. Unlike a claim that a number field reduces modulo 1021, e is on its
integral model. Starting from a flat integral model is essential. -/
theorem singlePrime {A F : Type*} [CommRing A] [Field F] [Module.Flat ℤ A]
    (e : A →+* F) : ∃ P : Ideal A, P ≤ RingHom.ker e ∧ P.IsPrime ∧
        P.LiesOver (⊥ : Ideal ℤ) := by
  let Q := RingHom.ker e
  let _ : Q.IsPrime := RingHom.ker_isPrime e
  obtain ⟨P,hP,hQ,h0⟩ := Q.exists_ideal_le_liesOver_of_le
    (p := (⊥ : Ideal ℤ)) (q := Q.under ℤ) bot_le
  exact ⟨P,hP,hQ,h0⟩

def U {A : Type*} [CommRing A] (r : A) : A := r*(1+r+r^2+r^3)
def quartic {A : Type*} [CommRing A] (r : A) : A := r^4-87*r^3-87*r^2-87*r+1

/-- Solving the reciprocal quartic reduces to two successive monic quadratics. -/
theorem reciprocal {A : Type*} [CommRing A] (y r : A)
    (hy : y^2-87*y-89=0) (hr : r^2+1=y*r) : quartic r=0 := by
  calc
   quartic r = (r^2+1)^2-87*r*(r^2+1)-89*r^2 := by unfold quartic; ring
   _ = r^2*(y^2-87*y-89) := by rw [hr]; ring
   _ = 0 := by rw [hy,mul_zero]

/-- This proves both homogeneous matching equations of the *original* map
(X²,X⁶+X,89X⁵+1), over the integral ring, not merely a finite field. -/
theorem originalPair {A : Type*} [CommRing A] (a r : A)
    (ha : a^5 * U r=1) (hr : quartic r=0) :
    (a^6+a)*(r*a)^2=((r*a)^6+r*a)*a^2 ∧
    (89*a^5+1)*(r*a)^2=(89*(r*a)^5+1)*a^2 := by
  constructor
  · apply sub_eq_zero.mp
    calc
     _ = a^3*r*(1-r)*(a^5*U r-1) := by unfold U; ring
     _ = 0 := by rw [ha]; ring
  · apply sub_eq_zero.mp
    calc
     _ = a^2*(1-r)*(-r*a^5*quartic r+(r+1)*(a^5*U r-1)) := by unfold U quartic; ring
     _ = 0 := by rw [hr,ha]; ring
end PaperISexticLift
