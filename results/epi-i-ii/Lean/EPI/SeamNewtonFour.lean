import EPI.SeamNewtonNodes

/-! The first three Newton identities over a commutative ring. Padding by a cube avoids truncated subtraction in small degrees. -/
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

theorem first_four [Nontrivial A] (f : ι → A) (s : Finset ι) :
    let P := nodes f s * X^3
    let u := ∑ i ∈ s, f i
    let v := ∑ i ∈ s, (f i)^2
    let w := ∑ i ∈ s, (f i)^3
    P.coeff (s.card+3) = 1 ∧ P.coeff (s.card+2) = -u ∧
      2 * P.coeff (s.card+1) = u^2-v ∧
      6 * P.coeff s.card = -u^3+3*u*v-2*w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nodes,coeff_X_pow]
  | @insert i s h ih =>
    dsimp only at ih ⊢
    have a : nodes f (insert i s) * X^3 = (X-C (f i))*(nodes f s * X^3) := by
      rw [nodes,prod_insert h,mul_assoc,nodes]
    have b : (nodes f s * X^3).coeff (s.card+3+1) = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      refine lt_of_le_of_lt natDegree_mul_le ?_
      rw [degree_nodes,natDegree_X_pow]
      omega
    simp only [a,card_insert_of_notMem h,sum_insert h,
      show s.card+1+3 = s.card+3+1 by omega,show s.card+1+2=s.card+2+1 by omega,
      step_coeff,b,ih.1,ih.2.1]
    refine ⟨by ring,by ring,?_,?_⟩
    · linear_combination ih.2.2.1
    linear_combination ih.2.2.2 - 3*f i * ih.2.2.1
end
end EPI.Incidence.Coble.NewtonFrame
