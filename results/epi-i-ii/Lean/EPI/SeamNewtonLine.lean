import EPI.SeamNewtonRecover

/-! Dehomogenize the fast binary form along an affine section complementary to the slow pole. -/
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

def along (v : Fin (n+1) → A) (x y l r : A) : Polynomial A :=
  ∑ i, C (v i) * (C x - C r * X)^i.rev.val * (C y + C l * X)^i.val

theorem along_eval (v : Fin (n+1) → A) (x y l r t : A) :
    (along v x y l r).eval t = Bridge.atPair (x-r*t) (y+l*t) (Seam.polynomial v) := by
  simp only [along,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_add,eval_sub,eval_X,Seam.eval_poly]

theorem along_map (v : Fin (n+1) → A) (x y l r : A) (σ : A →+* B) :
    (along v x y l r).map σ = along (σ ∘ v) (σ x) (σ y) (σ l) (σ r) := by
  simp only [along,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
    Polynomial.map_add,Polynomial.map_sub,Polynomial.map_X,Function.comp_apply]

theorem along_degree (v : Fin (n+1) → K) (x y l r : K) :
    (along v x y l r).natDegree ≤ n := by
  have g (a b : K) : (C a - C b * X).natDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    refine natDegree_add_le_of_degree_le (by simp) ?_
    rw [natDegree_neg]
    refine natDegree_mul_le.trans ?_;simp
  have f : (C y + C l * X).natDegree ≤ 1 := by
    exact natDegree_add_le_of_degree_le (by simp) (by
      refine natDegree_mul_le.trans ?_;simp)
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine natDegree_mul_le.trans ((Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) (natDegree_pow_le.trans
      (Nat.mul_le_mul_left _ (g x r)))))
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ f))).trans ?_)
  simp [Fin.val_rev]
  omega
end
end EPI.Incidence.Coble.NewtonFrame
