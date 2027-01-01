import EPI.SeamNodeLocalJacobian

/-! A two-row Newton step with prescribed values. The residual errors gain one power of the augmentation ideal. -/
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

variable {D E D' E' : Fin 2 → A}

def combine (D t : Fin 2 → A) := D 0 * t 0 + D 1 * t 1

theorem cramer (u : IsUnit (detRows D E)) (h : a ∈ I) (k : b ∈ I) :
    ∃ t, (∀ i, t i ∈ I) ∧ combine D t = a ∧ combine E t = b := by
  obtain ⟨c,r⟩ := isUnit_iff_exists_inv.mp u
  unfold detRows at r
  refine ⟨![c*(E 1*a-D 1*b),c*(D 0*b-E 0*a)],?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h)
        (Ideal.mul_mem_left _ _ k))
    · exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ k)
        (Ideal.mul_mem_left _ _ h))
  · simp only [combine,cons_val_zero,cons_val_one]
    linear_combination a * r
  · simp only [combine,cons_val_zero,cons_val_one]
    linear_combination b * r

theorem residual (p : ρ ∘ x = z) (q : ρ ∘ (x+y) = z)
    (t : ∀ i, y i ∈ I) (e : secant ρ z x x F D) (h : combine D y = a - eval x F) :
    a - eval (x+y) F ∈ RingHom.ker ρ * I := by
  obtain ⟨D',b,c⟩ := divided p q F
  have u (i) : D i - D' i ∈ RingHom.ker ρ := by
    rw [RingHom.mem_ker,map_sub,e.1,b,sub_self]
  rw [Pi.add_apply,Pi.add_apply,add_sub_cancel_left,add_sub_cancel_left] at c
  unfold combine at h
  have k : a - eval (x+y) F = (D 0-D' 0)*y 0+(D 1-D' 1)*y 1 := by
    linear_combination -h - c
  rw [k]
  exact Ideal.add_mem _ (Ideal.mul_mem_mul (u 0) (t 0)) (Ideal.mul_mem_mul (u 1) (t 1))

end
end EPI.Incidence.Coble.NodeLocal
