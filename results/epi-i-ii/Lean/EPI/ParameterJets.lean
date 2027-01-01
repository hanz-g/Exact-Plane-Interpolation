import EPI.JetDegeneration

/-! Each Taylor coefficient in the curve parameter is itself a
polynomial in the motion parameter. Evaluation commutes with the two
coefficient operations, even when the point of evaluation is zero. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K]

theorem swap_eval (r : K) (j : ℕ) (p : Plane K) :
    ((Bivariate.swap p).coeff j).eval r = (p.eval (C r)).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,coeff_add,eval_add,hp,hq,eval_add,coeff_add]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add,coeff_add,eval_add,hp,hq,eval_add,coeff_add]
    | monomial m a =>
      rw [Bivariate.swap_monomial_monomial,eval_monomial,← map_pow,coeff_mul_C,
        coeff_monomial,coeff_monomial]
      by_cases h : m = j <;> simp [h,eval_monomial]

def entry (b : K) (j : ℕ) (p : Plane K) :=
  (Bivariate.swap (p.map (taylorEquiv b).toRingHom)).coeff j

theorem entry_eval (b r : K) (j : ℕ) (p : Plane K) :
    (entry b j p).eval r = (taylor b (p.eval (C r))).coeff j := by
  have e : (taylorEquiv b).toRingHom (C r) = C r := taylor_C _ _
  rw [entry,swap_eval,← e,eval_map_apply,e]
  rfl

variable {I J : Type*} [Fintype J] {m : ℕ}

def testMatrix (m : ℕ) (b : I → K) (f : I → J → Plane K) :
    Matrix (I × Fin m) J K[X] := Matrix.of fun x a => entry (b x.1) x.2.val (f x.1 a)

def sectionAt (f : J → Plane K) (r : K) (v : J → K) :=
  ∑ a, C (v a) * (f a).eval (C r)

theorem row_eq (b : I → K) (f : I → J → Plane K) (r : K) (v : J → K) (i : I) (j : Fin m) :
    (atParam (testMatrix m b f) r).mulVecLin v (i,j) =
      (taylor (b i) (sectionAt (f i) r v)).coeff j.val := by
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_apply_eq_sum,sectionAt,map_sum,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro a _
  rw [atParam,Matrix.map_apply,testMatrix,Matrix.of_apply,coe_evalRingHom,entry_eval,
    taylor_mul,taylor_C,coeff_C_mul,mul_comm]

theorem test_iff (b : I → K) (f : I → J → Plane K) (r : K) (v : J → K) :
    (atParam (testMatrix m b f) r).mulVecLin v = 0 ↔
      ∀ i, (X-C (b i))^m ∣ sectionAt (f i) r v := by
  constructor
  · intro h i
    rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
    intro j hj
    exact (row_eq b f r v i ⟨j,hj⟩).symm.trans (congrFun h _)
  intro h
  funext ⟨i,j⟩
  have g := h i
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff] at g
  exact (row_eq b f r v i j).trans (g j.val j.isLt)

end
end EPI.Roster.Direct
