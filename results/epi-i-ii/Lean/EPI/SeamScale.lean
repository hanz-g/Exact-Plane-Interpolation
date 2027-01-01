import EPI.SeamAlign

/-! On the normalization each step adds one fixed unit. There is a single common factor of order one for all layers, including layer zero. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

def ratio (x : Point K) : Rat K := inc (finite x) ^ 2 / inc (V x 0) ^ 6

def common (x : Point K) : Rat K := inc (axis K) / (inc (V x 0) * inc (finite x))

theorem ratio_ne (x : Point K) : ratio x ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (inc_ne (finite_ne _))) (pow_ne_zero _ (inc_ne (chart_ne _)))

theorem ratio_regular (o : Marked.Open x) : Along 0 (ratio x) := by
  apply Along.cancel (rel_chart o).pow_right (p:=(V x 0)^6)
  rw [ratio,map_pow,mul_div_cancel₀ _ (pow_ne_zero _ (inc_ne (chart_ne x))),← map_pow]
  exact Along.regular _

theorem ratio_inverse (e : FieldOfDefinition →+* K) :
    Along 0 (ratio (point e))⁻¹ := by
  apply Along.cancel (rel_nodes e).pow_right (p:=(finite (point e))^2)
  rw [ratio,inv_div,map_pow,mul_div_cancel₀ _ (pow_ne_zero _ (inc_ne (finite_ne _))),← map_pow]
  exact Along.regular _

theorem common_order (e : FieldOfDefinition →+* K) :
    Along 1 (common (point e)) := by
  apply Along.cancel ((rel_chart (opens e)).mul_right (rel_nodes e))
  rw [common,map_mul,mul_div_cancel₀ _ (mul_ne_zero (inc_ne (chart_ne _)) (inc_ne (finite_ne _)))]
  rw [along_inc,pow_one]

theorem cancel_common (x : Point K) (t : Along (1+m) (common x * a)) :
    Along m a := by
  have l := (Along.regular (V x 0 * finite x)).mul t
  rw [zero_add,← mul_assoc,common,map_mul,mul_div_cancel₀ _
    (mul_ne_zero (inc_ne (chart_ne _)) (inc_ne (finite_ne _)))] at l
  exact Along.cancel_axis (m:=1) (by rwa [pow_one])

theorem Planar.normalize (t : Planar x n f p) :
    atNode x f = common x * inc p * ratio x ^ n := by
  obtain ⟨_,F,h,rfl,c⟩ := t
  have b := congrArg inc c
  rw [map_mul,← affine_formula _ h,map_mul,map_mul,map_pow,map_pow] at b
  have v := inc_ne (chart_ne x)
  have y := inc_ne (finite_ne x)
  unfold common ratio
  rw [div_pow,← pow_mul]
  field_simp
  rw [pow_succ] at b
  convert b using 1 <;> ring

end
end EPI.Incidence.Coble.Seam
