import EPI.SeamReesChangeComparison

/-! The shear on a triple overlap is forced by the base equations. Hence the normal coordinates satisfy the cocycle law. -/
namespace EPI.Incidence.Coble.ReesChange
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

variable {j' j'' a' b' c : A}

theorem combine (r : j' = a*j+b*h) (t : j'' = a'*j'+b'*h) :
    j'' = (a'*a)*j+(a'*b+b')*h := by
  rw [t,r]
  ring

theorem cocycle (l : Sequence j h) (r : j' = a*j+b*h) (t : j'' = a'*j'+b'*h)
    (p : j'' = (a'*a)*j+c*h) : c = a'*b+b' := by
  have e := add_left_cancel (p.symm.trans (combine r t))
  apply sub_eq_zero.mp
  apply l.parameter
  rw [mul_sub,mul_comm h,mul_comm h,e,sub_self]

theorem coordinates (l : Sequence j h) (r : j' = a*j+b*h) (t : j'' = a'*j'+b'*h)
    (p : j'' = (a'*a)*j+c*h) (σ : A →+* B) (x y : B) :
    σ a' * (σ a*x + σ b*y) + σ b'*y = σ (a'*a)*x + σ c*y := by
  rw [cocycle l r t p,map_mul,map_add,map_mul]
  ring

theorem normal_inverse (e : a*a' = 1) (b u v : A) :
    a' * (a*u + b*v) + (-(a'*b))*v = u := by
  linear_combination u * e

def normalChange (a b : A) (l : IsUnit a) : (A × A) ≃ (A × A) :=
  let w := l.unit
  { toFun := fun p => (a*p.1+b*p.2,p.2)
    invFun := fun p => (↑w⁻¹*p.1 + (-(↑w⁻¹*b))*p.2,p.2)
    left_inv := fun p => Prod.ext (normal_inverse (show a*↑w⁻¹ = 1 from w.mul_inv) b _ _) rfl
    right_inv := fun p => by
      refine Prod.ext ?_ rfl
      change a*(↑w⁻¹*p.1 + (-(↑w⁻¹*b))*p.2) + b*p.2 = p.1
      have e : a*↑w⁻¹ = 1 := w.mul_inv
      linear_combination (p.1-b*p.2) * e }

end
end EPI.Incidence.Coble.ReesChange
