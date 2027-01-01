import EPI.SeamNewtonEleven

/-! Three universal coefficient polynomials recover the sum and two centered moments without any division. -/
namespace EPI.Incidence.Coble.NewtonFrame
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame
open Polynomial Bridge
variable {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {f : ι → A} {g : ι → K}
variable {p : Polynomial K} {a b c d : K} {e : FieldOfDefinition →+* K}
variable {m n : ℕ}

variable {h : Fin 11 → K} {F : Polynomial A}

def sumNumer (P : Polynomial A) := -P.coeff 10

def twoNumer (P : Polynomial A) :=
  110*(sumNumer P)^2 - 242*P.coeff 11*P.coeff 9

def threeNumer (P : Polynomial A) :=
  990*(sumNumer P)^3 - 3267*(sumNumer P)*P.coeff 11*P.coeff 9 -
    3993*(P.coeff 11)^2*P.coeff 8

theorem sum_nodes (f : Fin 11 → K) (r : K) :
    sumNumer (C r * nodes f univ) = r * ∑ i, f i := by
  rw [sumNumer,coeff_C_mul,(eleven f).2.1,mul_neg,neg_neg]

theorem lead_nodes (f : Fin 11 → K) (r : K) :
    (C r * nodes f univ).coeff 11 = r := by
  rw [coeff_C_mul,(eleven f).1,mul_one]

theorem two_nodes (f : Fin 11 → K) (r : K) :
    twoNumer (C r * nodes f univ) = r^2*moment f 2 := by
  rw [twoNumer,sum_nodes,lead_nodes,coeff_C_mul,second]
  linear_combination -121*r^2*(eleven f).2.2.1

theorem three_nodes [CharZero K] (f : Fin 11 → K) (r : K) :
    threeNumer (C r * nodes f univ) = r^3*moment f 3 := by
  rw [threeNumer,sum_nodes,lead_nodes,coeff_C_mul,coeff_C_mul,third]
  apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
  linear_combination -3267*r^3*(∑ i, f i)*(eleven f).2.2.1 - 1331*r^3*(eleven f).2.2.2
end
end EPI.Incidence.Coble.NewtonFrame
