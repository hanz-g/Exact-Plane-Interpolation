import EPI.WeightedGraph

/-! The parity decomposition and determinant identity of I (13.5).
No hypothesis on the characteristic is needed for the determinant. -/
namespace EPI.Roster.Transform
open EPI.Sextic.Sample EPI.Roster.Rect Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K]

theorem parity (p : K[X]) : ∃ a b : K[X], p = a.comp (X^2) + X * b.comp (X^2) := by
  induction p using Polynomial.induction_on with
  | C c => exact ⟨C c,0,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,ha⟩ := hp
    obtain ⟨c,d,hc⟩ := hq
    refine ⟨a+c,b+d,?_⟩
    rw [add_comp,add_comp,ha,hc]
    ring
  | monomial n c ih =>
    obtain ⟨a,b,ha⟩ := ih
    refine ⟨X*b,a,?_⟩
    rw [pow_succ,← mul_assoc,ha,mul_comp,X_comp]
    ring

theorem comp_sq_inj : Function.Injective (fun p : K[X] => p.comp (X^2)) := by
  intro p q h
  apply sub_eq_zero.mp
  have e : (p-q).comp (X^2) = 0 := (sub_comp ..).trans (sub_eq_zero.mpr h)
  rcases comp_eq_zero_iff.mp e with z | ⟨_,bad⟩
  · exact z
  have b := congrArg natDegree bad
  rw [natDegree_X_pow,natDegree_C] at b
  contradiction

variable (a : Contact → K)

def evenPart := (parity (product a ^ 2)).choose
def oddPart := (parity (product a ^ 2)).choose_spec.choose
def delta := product (fun e => a e ^ 2)

theorem split_sq :
    product a ^ 2 = (evenPart a).comp (X^2) + X * (oddPart a).comp (X^2) :=
  (parity (product a ^ 2)).choose_spec.choose_spec

theorem split_neg :
    reflected a ^ 2 = (evenPart a).comp (X^2) - X * (oddPart a).comp (X^2) := by
  rw [reflected,← pow_comp,split_sq,add_comp,comp_assoc,mul_comp,X_comp,comp_assoc,
    pow_comp,X_comp,neg_sq,neg_mul,sub_eq_add_neg]

theorem norm_sq : (delta a).comp (X^2) = product a * reflected a := by
  rw [delta,product,prod_comp,product,reflected_eq,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [sub_comp,X_comp,C_comp,map_pow,map_neg]
  ring

theorem determinant :
    evenPart a ^ 2 - X * oddPart a ^ 2 = delta a ^ 2 := by
  apply comp_sq_inj
  dsimp only
  rw [sub_comp,pow_comp,mul_comp,X_comp,pow_comp,pow_comp,norm_sq,mul_pow,
      split_sq,split_neg]
  ring

theorem product_degree : (product a).natDegree = 20 := by
  simp [product,Contact]

theorem delta_degree : (delta a).natDegree = 20 := product_degree _

theorem delta_ne : delta a ≠ 0 := by
  intro e
  have z := delta_degree a
  rw [e,natDegree_zero] at z
  contradiction

theorem delta_monic : (delta a).Monic := by
  unfold delta product
  exact monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem degrees [CharZero K] :
    (evenPart a).natDegree ≤ 20 ∧ (oddPart a).natDegree < 20 := by
  have deg : (product a ^ 2).natDegree = 40 := by rw [natDegree_pow,product_degree]
  have rd : (reflected a ^ 2).natDegree = 40 := by rw [reflected_degree]
  have h₁ : (evenPart a).comp (X^2) * 2 = product a ^ 2 + reflected a ^ 2 := by
    rw [split_sq,split_neg]
    ring
  have h₂ : (oddPart a).comp (X^2) * X * 2 = product a ^ 2 - reflected a ^ 2 := by
    rw [split_sq,split_neg]
    ring
  have h := natDegree_add_le (product a ^ 2) (reflected a ^ 2)
  have g := natDegree_sub_le (product a ^ 2) (reflected a ^ 2)
  rw [← h₁,deg,rd,show (2 : K[X]) = C (2 : K) by rw [map_ofNat],natDegree_mul_C (by norm_num),
    natDegree_comp,natDegree_X_pow] at h
  rw [← h₂,deg,rd,show (2 : K[X]) = C (2 : K) by rw [map_ofNat],natDegree_mul_C (by norm_num)] at g
  by_cases z : oddPart a = 0
  · rw [z,natDegree_zero]
    omega
  have nz : (oddPart a).comp (X^2) ≠ 0 := by
    intro zz
    exact z (comp_sq_inj (show (oddPart a).comp (X^2) = (0 : K[X]).comp (X^2) by simp [zz]))
  rw [natDegree_mul nz X_ne_zero,natDegree_X,natDegree_comp,natDegree_X_pow] at g
  omega

end
end EPI.Roster.Transform
