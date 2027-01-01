import EPI.SeamMomentsLift

/-! Two consecutive invertible centered moments kill the linear part. Invertibility of the cardinal kills the translation, even in rings. -/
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

theorem fixed_moment (p : Equiv.Perm ι) (l : ∀ i, f (p i) = a*f i+b)
    (u : IsUnit (moment f n)) : a^n = 1 := by
  have d : f ∘ p = fun i => a * f i + b := funext l
  have e := moment_perm f p n
  rw [d,moment_affine] at e
  exact u.mul_right_cancel (e.trans (one_mul _).symm)

theorem fixed_origin (p : Equiv.Perm ι) (l : ∀ i, f (p i) = f i+b)
    (c : IsUnit (Fintype.card ι : A)) : b = 0 := by
  have e := Equiv.sum_comp p f
  simp only [l,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at e
  exact c.mul_left_cancel ((add_left_cancel (e.trans (add_zero _).symm)).trans (mul_zero _).symm)

theorem rigid (c : IsUnit (Fintype.card ι : A))
    (u : IsUnit (moment f 2)) (v : IsUnit (moment f 3))
    (p : Equiv.Perm ι) (l : ∀ i, f (p i) = a*f i+b) : a = 1 ∧ b = 0 := by
  have h := fixed_moment p l u
  have k := fixed_moment p l v
  rw [show (3:ℕ) = 2+1 from rfl,pow_succ,h,one_mul] at k
  exact ⟨k,fixed_origin (f:=f) p (fun i => by rw [l,k,one_mul]) c⟩
end
end EPI.Incidence.Coble.Moments
