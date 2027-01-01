import EPI.NormalOrders

/-! The conductor and the finite branch product have simple zeros. For a finite branch the chosen affine chart denominator does not vanish. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

open Module
variable {e : FieldOfDefinition →+* K} {d m n : ℕ} {a : Div}

variable {i : Fin 9} {j : Ten} {b : Branch} {Q U : H 2 K}

def SimpleAt (x : Point K) (b : Branch) (Q : H 2 K) :=
  ∃ r, Q = ell x b * r ∧ eval (branch x b) r ≠ 0

theorem conductor_simple_at (o : Marked.Open x) (b : Branch) :
    SimpleAt x b (conductor x) := by
  refine ⟨∏ i ∈ univ.erase b, ell x i,(mul_prod_erase _ _ (mem_univ b)).symm,?_⟩
  rw [map_prod]
  exact prod_ne_zero_iff.mpr fun i h => other_ne o (mem_erase.mp h).1.symm

theorem finite_simple (o : Marked.Open x) (i : Fin 9) (b : Bool) :
    SimpleAt x (some i,b) (finite x) := by
  rw [← product_linear]
  refine ⟨∏ j ∈ univ.erase (i,b), linear x j,
    (mul_prod_erase _ _ (mem_univ (i,b))).symm,?_⟩
  rw [map_prod]
  apply prod_ne_zero_iff.mpr
  intro j h
  have y := Cusp.distinct (i:=(i,b)) (j:=j) o (mem_erase.mp h).1.symm
  simp only [Cusp.spot] at y
  exact y

theorem chart_right (e : FieldOfDefinition →+* K) (l : ordered j = some i) :
    eval (branch (point e) (some i,true)) (V (point e) 0) ≠ 0 := by
  have b := chart e j
  rw [actual_node,l,mark,paired (opens e) (point_solves e),Pi.smul_apply] at b
  rw [← pull_X,pull_at,eval_X]
  exact right_ne_zero_of_mul b

theorem SimpleAt.mul (h : SimpleAt x b Q) (a : eval (branch x b) U ≠ 0) :
    SimpleAt x b (Q*U) := by
  obtain ⟨r,l,v⟩ := h
  exact ⟨r*U,by rw [l,mul_assoc],by rw [map_mul];exact mul_ne_zero v a⟩

theorem SimpleAt.exact_two (h : SimpleAt x b Q) (l : SimpleAt x b U) :
    ell x b ^ 2 ∣ Q*U ∧ ¬ell x b ^ 3 ∣ Q*U := by
  obtain ⟨r,rfl,a⟩ := h
  obtain ⟨s,rfl,c⟩ := l
  rw [mul_mul_mul_comm,← pow_two]
  refine ⟨dvd_mul_right _ _,fun e => ?_⟩
  rw [show (3:ℕ) = 2+1 from rfl,pow_succ] at e
  have z := (mul_dvd_mul_iff_left (pow_ne_zero 2 (ell_prime x b).ne_zero)).mp e
  have y := map_dvd (eval (branch x b)) z
  rw [ell,vanish_self,zero_dvd_iff,map_mul] at y
  exact mul_ne_zero a c y

end
end EPI.Incidence.Coble.Normal
