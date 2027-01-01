import EPI.SeamMomentsRing

/-! The projective stabilizer of the pole and the fast root divisor is scalar, functorially over commutative rings. -/
namespace EPI.Incidence.Coble.Moments
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastSmooth EPI.Incidence.Coble.FastContacts
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} [Fintype ι] {f g : ι → A} {a b : A} {x : Point K}
variable {e : FieldOfDefinition →+* K} {n : ℕ}

variable {I : Ideal A} {d x₀ : A}

def productAt (f : ι → A) (u v : A) := ∏ j, (v - f j*u)

theorem productAt_scale (f : ι → A) (u v r : A) :
    productAt f (r*u) (r*v) = r^(Fintype.card ι) * productAt f u v := by
  dsimp only [productAt]
  rw [← card_univ,← prod_const,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  ring

theorem scale_root (f : ι → A) (r : A) (j : ι) :
    productAt f r (r*f j) = 0 := by
  apply prod_eq_zero (mem_univ j)
  rw [mul_comm,sub_self]

theorem projective_rigidity {c d : A} (l : Distinct f) (w : IsUnit (Fintype.card ι : A))
    (u : IsUnit (moment f 2)) (v : IsUnit (moment f 3))
    (n : IsUnit (a*d-b*c)) (z : b = 0)
    (r : ∀ j, productAt f (a+b*f j) (c+d*f j) = 0) :
    IsUnit a ∧ d = a ∧ c = 0 := by
  subst b
  rw [zero_mul,sub_zero,IsUnit.mul_iff] at n
  obtain ⟨e,t⟩ := isUnit_iff_exists_inv.mp n.1
  have i : IsUnit e := IsUnit.of_mul_eq_one_right a t
  have b : Carries f (fun j => (e*d)*f j+e*c) := by
    intro j
    have k := r j
    rw [zero_mul,add_zero] at k
    have y := productAt_scale f a (c+d*f j) e
    rw [k,mul_zero,mul_comm e a,t,mul_add,← mul_assoc,add_comm (e*c)] at y
    simpa only [productAt,mul_one] using y
  obtain ⟨o,p⟩ := affine_rigidity l w u v (i.mul n.2) b
  exact ⟨n.1,i.mul_left_cancel (o.trans ((mul_comm _ _).trans t).symm),
    i.mul_left_cancel (p.trans (mul_zero _).symm)⟩
end
end EPI.Incidence.Coble.Moments
