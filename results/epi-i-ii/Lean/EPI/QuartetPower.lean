import EPI.QuartetResidual

/-! Below degree 2m the four equal marks admit no section. In degree
2m the entire kernel consists of homogeneous binary forms evaluated on
the two members of the conic pencil. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

theorem below (h : General a b c d) (u : Fits a b c d m f)
    (bnd : f.totalDegree < 2*m) : f = 0 := by
  induction m generalizing f with
  | zero => omega
  | succ m ih =>
    have z := forced (neq h.abc) u.one u.two (by omega)
    obtain ⟨g,rfl⟩ := factor_pair h u bnd.le z
    by_cases t : g = 0
    · rw [t,mul_zero]
    rw [totalDegree_mul_of_isDomain (P_nonzero h) t,P_degree h] at bnd
    rw [ih (residual h u) (by omega),mul_zero]

def binary (x y : R K) (m : ℕ) : (Fin (m+1) → K) →ₗ[K] R K where
  toFun s := ∑ i, C (s i) * (x^i.val * y^(m-i.val))
  map_add' s t := by simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' r s := by
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,RingHom.id_apply,Finset.mul_sum,
      Algebra.smul_def,mul_assoc]
    rfl

theorem binary_zero (x y : R K) (s : Fin 1 → K) :
    binary x y 0 s = C (s 0) := by
  change ∑ i : Fin 1, C (s i) * (x^i.val * y^(0-i.val)) = _
  simp

theorem binary_succ (x y : R K) (s : Fin (m+2) → K) :
    binary x y (m+1) s = C (s 0)*y^(m+1) + x*binary x y m (fun i => s i.succ) := by
  simp only [binary,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,Nat.sub_zero,one_mul,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.val_succ,Nat.add_sub_add_right,pow_succ]
  ring

theorem expand (h : General a b c d) (u : Fits a b c d m f) (bnd : f.totalDegree ≤ 2*m) :
    ∃ s, f = binary (P a b c d) (Q a b c d) m s := by
  induction m generalizing f with
  | zero =>
    refine ⟨fun _ => f.coeff 0,?_⟩
    rw [binary_zero]
    exact totalDegree_eq_zero_iff_eq_C.mp (by omega)
  | succ m ih =>
    obtain ⟨s,g,e,z,l⟩ := split h u bnd
    obtain ⟨v,hv⟩ := ih z l
    refine ⟨Fin.cons s v,?_⟩
    rw [binary_succ,Fin.cons_zero]
    simp only [Fin.cons_succ]
    rwa [← hv]

theorem independent (h : General a b c d) (m : ℕ) :
    Function.Injective (binary (P a b c d) (Q a b c d) m) := by
  induction m with
  | zero =>
    intro s t e
    rw [binary_zero,binary_zero] at e
    funext i
    rw [show i = 0 by omega]
    simpa only [eval_C] using congrArg (eval (fun _ : Fin 2 => (0 : K))) e
  | succ m ih =>
    intro s t e
    rw [binary_succ,binary_succ] at e
    have E := congrArg (restrict a b) e
    have z : restrict a b (P a b c d) = 0 := by
      have le : restrict a b (eqn a b) = 0 := by
        simp only [eqn,map_sub,map_mul,restrict_C,restrict_x,restrict_y,coord]
        ring
      rw [P,map_mul,le,zero_mul]
    have c : s 0 = t 0 := by
      simp only [map_add,map_mul,z,zero_mul,add_zero,restrict_C,map_pow] at E
      exact Polynomial.C_injective (mul_right_cancel₀ (pow_ne_zero _ (Q_restrict h)) E)
    rw [c] at e
    have tail := ih (mul_left_cancel₀ (P_nonzero h) (add_left_cancel e))
    funext i
    cases i using Fin.cases with
    | zero => exact c
    | succ j => exact congrFun tail j

end
end EPI.Quartet
