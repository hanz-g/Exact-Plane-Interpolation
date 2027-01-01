import EPI.CobleStrictPair

/-! Equality in the Lorentz inequality and integral coordinates along a primitive null ray. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
variable {a b : Div}

theorem lagrange (a b : Div) :
    (∑ i, (a.1*b.2 i - b.1*a.2 i)^2) =
      2*a.1*b.1*pair a b - a.1^2*norm b - b.1^2*norm a := by
  calc
    _ = ∑ i, (a.1^2 * b.2 i^2 + b.1^2 * a.2 i^2 - 2*a.1*b.1 * (a.2 i*b.2 i)) := by
      exact sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
                       norm_formula,norm_formula,pair];ring

theorem Future.proportional (h : Future a) (t : Future b) (p : pair a b = 0) :
    a.1 • b = b.1 • a := by
  have g := lagrange a b
  rw [p,mul_zero] at g
  have z : ∑ i, (a.1*b.2 i - b.1*a.2 i)^2 = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun _ _ => sq_nonneg _)
    rw [g]
    have := mul_nonneg (sq_nonneg a.1) t.2
    have := mul_nonneg (sq_nonneg b.1) h.2
    omega
  have e := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp z
  refine Prod.ext (by simp [mul_comm]) (funext fun i => ?_)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (e i (mem_univ _)))

structure Null (a : Div) : Prop where
  degree : 0 < a.1
  square : norm a = 0
  orth : Kdot a = 0

structure Primitive (a : Div) : Prop extends Null a where
  primitive : ∃ c : Div →+ ℤ, c a = 1

theorem Null.future (u : Null a) : Future a := ⟨u.degree,u.square.ge⟩

theorem Null.lower (u : Null a) : 3 ≤ a.1 :=
  least_degree (by have := u.degree;omega) u.square.ge u.orth
    (fun e => by have := u.degree;rw [e] at this;exact (lt_irrefl (0:ℤ)) this)

theorem Primitive.coordinate (u : Primitive a) (t : Future b) (p : pair a b = 0) :
    ∃ q : ℤ, 0 < q ∧ b = q • a := by
  obtain ⟨c,w⟩ := u.primitive
  have e := u.toNull.future.proportional t p
  have v := congrArg c e
  rw [map_zsmul,map_zsmul,w,zsmul_eq_mul,zsmul_eq_mul,mul_one] at v
  change a.1 * c b = b.1 at v
  have j : 0 < c b := pos_of_mul_pos_right (v.symm ▸ t.1) u.degree.le
  refine ⟨c b,j,?_⟩
  have k : a.1 • b = a.1 • (c b • a) := by rw [e,← mul_smul,v]
  exact smul_right_injective _ (ne_of_gt u.degree) k

end
end EPI.Incidence.Coble
