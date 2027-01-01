import EPI.WeightedArc
import EPI.LiftedRay

/-! Nonzero denominators and the first derivative of Δ, for either
normalization coordinate. -/
namespace EPI.Roster.Transform
open EPI.Sextic.Sample EPI.Roster.Rect Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a : Contact → K}

structure Regular (a : Contact → K) : Prop where
  nonzero : ∀ e, a e ≠ 0
  separated : Function.Injective (fun e => a e ^ 2)

def tangent (a : Contact → K) (e : Contact) :=
  (derivative (product a)).eval (a e)

theorem Regular.injective (h : Regular a) : Function.Injective a :=
  fun _ _ e => h.separated (congrArg (· ^ 2) e)

theorem Regular.sep (h : Regular a) : Function.Injective (fun e => -a e) :=
  fun _ _ e => h.injective (neg_injective e)

theorem tangent_formula (a : Contact → K) (e : Contact) :
    tangent a e = ∏ b ∈ Finset.univ.erase e, (a e - a b) := by
  rw [tangent,product,← Finset.mul_prod_erase _ _ (Finset.mem_univ e),derivative_mul,
    eval_add,eval_mul,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,
    derivative_sub,derivative_X,derivative_C,sub_zero,eval_one,one_mul,eval_prod]
  simp only [eval_sub,eval_X,eval_C]

theorem Regular.tangent_ne (h : Regular a) (e : Contact) : tangent a e ≠ 0 := by
  rw [tangent_formula]
  exact Finset.prod_ne_zero_iff.mpr
    (fun _ hb => sub_ne_zero.mpr (h.injective.ne (Finset.mem_erase.mp hb).1.symm))

theorem Regular.den_ne [CharZero K] (h : Regular a) (e : Contact) : den a e ≠ 0 := by
  rw [den,product,eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun b _ => ?_
  rw [eval_sub,eval_X,eval_C]
  apply sub_ne_zero.mpr
  intro he
  have eq : e = b := h.separated (by simp only [← he,neg_sq])
  rw [← eq] at he
  exact h.nonzero e ((neg_eq_self.mp he))

theorem Regular.slope_ne [CharZero K] (h : Regular a) (e : Contact) : slope a e ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (h.nonzero e)) (h.tangent_ne e)

theorem delta_deriv (a : Contact → K) (e : Contact) :
    2*a e*(derivative (delta a)).eval (a e ^ 2) = tangent a e * den a e := by
  have h := congrArg (eval (a e)) (congrArg derivative (norm_sq a))
  rw [derivative_comp,derivative_X_pow,eval_mul,eval_mul,eval_C,eval_pow,eval_X,
    eval_comp,eval_pow,eval_X,derivative_mul,eval_add,eval_mul,eval_mul,at_branch,
    zero_mul,add_zero,reflected_eval] at h
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,tangent] using h

theorem odd_value (a : Contact → K) (e : Contact) :
    2*a e*(oddPart a).eval (a e ^ 2) = -(den a e ^ 2) := by
  have h := (on_graph a (a e)).1
  have g := (on_graph a (a e)).2.2.1
  rw [s₀,mul_one,coe_evalRingHom,at_branch,zero_pow (by decide : 2 ≠ 0)] at h
  rw [r₀,mul_one,coe_evalRingHom] at g
  unfold den
  linear_combination h - g

variable (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]

theorem coords_regular : Regular (coords K) where
  nonzero e := ((unit_iff.mpr (point_nonzero e)).map (embed K)).ne_zero
  separated := by
    intro e f h
    change (embed K (point e))^2 = (embed K (point f))^2 at h
    rw [← map_pow,← map_pow] at h
    have g := congrArg reduce (embed_injective K h)
    rw [map_pow,map_pow,point,point,model.branch_residue,model.branch_residue] at g
    have z := PaperIFiveSextic.square20_distinct g
    rcases e with ⟨j,i,s⟩
    rcases f with ⟨l,k,r⟩
    simp only [Prod.mk.injEq] at z
    exact Prod.ext z.2.2 (Prod.ext z.2.1 z.1)

theorem shifted_regular : Regular (plus (coords K)) :=
  ⟨(plus_lifted K).1,(plus_lifted K).2⟩

end
end EPI.Roster.Transform
