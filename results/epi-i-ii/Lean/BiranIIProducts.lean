import BiranIIVanPoly
import BiranIIInterpolation

/-! Effective plane classes: products and their degree bounds, read
    straight from the values on affine lines. -/
namespace BiranII
open Module LinearMap Polynomial
noncomputable section
variable {K : Type*} [Field K] {d e : ℕ}

theorem line_degree (p w : K × K) (c : Lower K (d+1)) :
    (planeLine p w c).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ (fun i _ => (restrictLine_bound p w (c i)).trans
    (Nat.le_of_lt_succ i.isLt))

variable [Infinite K]

theorem recover_coefficients {c : Lower K d} (h : planeValue c = 0) : c = 0 := by
  funext i
  apply (hom_zero_iff (c i)).mpr
  intro w
  have h0 : planeLine 0 w c = 0 := by
    apply Polynomial.funext
    intro t
    rw [planeLine_eval,h,Pi.zero_apply,eval_zero]
  have e := origin_coeff c w i.val
  rw [h0,coeff_zero,layer_in] at e
  exact e.symm

def polynomialValues (K : Type*) [Field K] (d : ℕ) : Lower K d →ₗ[K] (K × K → K) where
  toFun := planeValue
  map_add' := value_add
  map_smul' := by
    intro a c
    funext w
    rw [Pi.smul_apply,planeValue,planeValue,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (valueMap K i.val w).map_smul a (c i)

theorem values_injective (K : Type*) [Field K] [Infinite K] (d : ℕ) :
    Function.Injective (polynomialValues K d) :=
  (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun _ h => recover_coefficients h))

theorem bounded_product (c : Lower K (d+1)) (b : Lower K (e+1)) :
    ∃ a : Lower K (d+e+1), planeValue a = planeValue c * planeValue b := by
  obtain ⟨k,h,q⟩ := finite_plane_mul (f := planeValue c) (g := planeValue b)
    ⟨_,c,rfl⟩ ⟨_,b,rfl⟩
  refine ⟨truncatedJet 0 (d+e+1) k h,?_⟩
  funext w
  have el : planeLine 0 w h = planeLine 0 w c * planeLine 0 w b := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,planeLine_eval,planeLine_eval,planeLine_eval,q,Pi.mul_apply]
  have he : (planeLine 0 w h).natDegree ≤ d+e := by
    rw [el]
    exact natDegree_mul_le.trans (Nat.add_le_add (line_degree _ _ _) (line_degree _ _ _))
  have a := planeLine_eval 0 w h 1
  rw [one_smul,zero_add,q,eval_eq_sum_range' (Nat.lt_succ_of_le he),
    ← Fin.sum_univ_eq_sum_range] at a
  refine Eq.trans ?_ a
  exact Finset.sum_congr rfl fun i _ => by
    rw [one_pow,mul_one,planeLine_coeff 0 w h (d+e+1) i]

end
end BiranII
