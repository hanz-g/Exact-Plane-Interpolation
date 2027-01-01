import EPI.JetInterpolation

/-! Recover the global contact factor from the finite tests
z = y² + 1/l. The evaluation identity clears a single scalar l^q. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
variable {d m q : ℕ}
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

def traceAt (c l : K) (a : BasisIndex d) :=
  tr c a * (product (param c) * rhs c l) ^ power a

def traceSum (c l : K) (v : BasisIndex d → K) :=
  ∑ a, C (v a) * traceAt c l a

def Good (c : K) (m : ℕ) (v : BasisIndex d → K) : Prop :=
  ∀ (e : Contact) (i : Fin (d/6+1)),
    (X-C (param c e))^m ∣ traceSum c (sample K i) v

omit [CharZero K] [IsAlgClosed K] in
theorem eval_L (i : Fin (q+1)) : (L K).eval (fiberAt K i) = C (sample K i)⁻¹ := by
  rw [L,eval_sub,eval_X,eval_C,fiberAt,add_sub_cancel_left]

theorem eval_E (c : K) (i : Fin (q+1)) :
    (E c).eval (fiberAt K i) =
    C (sample K i)⁻¹ * (product (param c) * rhs c (sample K i)) := by
  have u : C (sample K i)⁻¹ * C (sample K i) = (1 : K[X]) := by
    rw [← map_mul,inv_mul_cancel₀ (sample_ne K i),map_one]
  rw [E,eval_mul,eval_add,eval_C,eval_mul,eval_C,eval_L,rhs]
  linear_combination -(product (param c))^2 * u

theorem form_at (c : K) (i : Fin (d/6+1)) (a : BasisIndex d) :
    (form c a).eval (fiberAt K i) =
      C (sample K i)⁻¹ ^ (d/6) * traceAt c (sample K i) a := by
  rw [form,eval_mul,eval_mul,eval_C,eval_pow,eval_pow,eval_L,eval_E,mul_pow,traceAt]
  calc
    _ = (C (sample K i)⁻¹ ^ (d/6 - power a) * C (sample K i)⁻¹ ^ power a) *
        (tr c a * (product (param c) * rhs c (sample K i)) ^ power a) := by ring
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel (power_le a)]

theorem num_at (c : K) (i : Fin (d/6+1)) (v : BasisIndex d → K) :
    (numerator c d v).eval (fiberAt K i) =
      C (sample K i)⁻¹ ^ (d/6) * traceSum c (sample K i) v := by
  rw [num_eq,eval_finsetSum,traceSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [eval_mul,eval_C,form_at,mul_left_comm]

theorem divides {c : K} {v : BasisIndex d → K} (h : Good c m v) :
    C (product (param c)^m) ∣ numerator c d v := by
  apply interpolate_dvd (fiberAt K) (fiber_sep K) (num_bound c v).1
  intro i
  rw [num_at]
  exact dvd_mul_of_dvd_right (all_dvd (param_inj c) (fun e => h e i)) _

theorem degree_divided {c : K} {v : BasisIndex d → K} {f : Plane K} {h : ℕ}
    (hh : 6*d+2*(d/6) = 20*m+h) (e : numerator c d v = C (product (param c)^m) * f) :
    Bidegree h (d/6) f := by
  by_cases z : f = 0
  · simp [z,Bidegree]
  have g := (bidegree_iff _).mp (num_bound c v)
  have n := pow_ne_zero m (product_nonzero (param c))
  rw [e,natDegree_C_mul n,map_mul,Bivariate.swap_C,
    natDegree_mul _ (Bivariate.swap.injective.ne (by simpa using z)),natDegree_map,
    natDegree_pow,product_degree] at g
  · exact (bidegree_iff _).mpr ⟨g.1,by omega⟩
  exact (map_ne_zero_iff _ z_injective).mpr n

end
end EPI.Roster.Direct
