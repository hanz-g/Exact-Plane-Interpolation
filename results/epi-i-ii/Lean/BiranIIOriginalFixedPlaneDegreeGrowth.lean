import BiranIINativeTopJetTraceDefects
import BiranIIInterpolation

/-! Paper II, Corollary 4.7: the actual fixed marked jet kernels can grow by at most one binary
layer in each increase of the degree cutoff. This uses the existing exact kernel of the actual
top trace, without a genericity or rank hypothesis and without changing the marks. -/
namespace BiranII
open LinearMap Module BiranII.NativeTopJetTraceMotion BiranII.NativeTopJetTraceDefects
set_option autoImplicit false
noncomputable section
universe u v
variable {k : Type u} [Field k] {J : Type v}

theorem actual_fixed_planeDim_one_layer_bound
    (n : J → ℕ) (p : J → k × k) (d : ℕ) :
    planeDim n p (d+1) ≤ planeDim n p d + (d+1) := by
  have h := (topJetTrace n p d).finrank_range_add_finrank_ker
  rw [actual_topJetTrace_beta_dimension] at h
  have hR := (range (topJetTrace n p d)).finrank_le
  have hS : finrank k (Layer k d) = d+1 := by simp [Layer]
  rw [hS] at hR
  unfold planeDim
  omega

theorem actual_fixed_planeDim_degree_growth_bound
    (n : J → ℕ) (p : J → k × k) (a b : ℕ) (hab : a ≤ b) :
    planeDim n p b ≤ planeDim n p a + (b-a)*b := by
  have h (j : ℕ) :
      planeDim n p (a+j) ≤ planeDim n p a + j*(a+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      change planeDim n p (a+j+1) ≤ planeDim n p a + (j+1)*(a+j+1)
      have hMul : j*(a+j) ≤ j*(a+j+1) :=
        Nat.mul_le_mul_left j (Nat.le_succ (a+j))
      calc
        _ ≤ planeDim n p (a+j) + (a+j+1) :=
          actual_fixed_planeDim_one_layer_bound n p (a+j)
        _ ≤ planeDim n p a + j*(a+j) + (a+j+1) :=
          Nat.add_le_add_right ih _
        _ ≤ planeDim n p a + j*(a+j+1) + (a+j+1) := by omega
        _ = _ := by ring
  have he : a+(b-a) = b := by omega
  simpa only [he] using h (b-a)

end
end BiranII
