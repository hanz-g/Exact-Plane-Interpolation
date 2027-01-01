import BiranIIVanishing

/-! Euler identity on successive quotients of a point ideal. It is enough
    to know the first-order identity, not the full formal completion. -/
namespace BiranII
open Module
noncomputable section
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  (T : Frame K A) (p : A →ₐ[K] K)

def centerFun (a : A) : A := a - algebraMap K A (p a)

theorem center_mem (a : A) : centerFun p a ∈ atPoint p := by
  rw [mem_atPoint,centerFun,map_sub,AlgHom.commutes]
  exact sub_self (p a)

def eulerField : Module.End K A :=
  centerFun p T.x • T.X + centerFun p T.y • T.Y

theorem euler_rule : derivationRule (eulerField T p) := by
  intro a b
  simp only [eulerField,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,T.hx a b,T.hy a b]
  ring

def cotangentIdentity : Prop := ∀ a ∈ atPoint p, a - eulerField T p a ∈ atPoint p ^ 2

theorem euler_mod (h : cotangentIdentity T p) (n : ℕ) {a : A}
    (ha : a ∈ atPoint p ^ n) :
    (n : A) * a - eulerField T p a ∈ atPoint p ^ (n+1) := by
  induction n generalizing a with
  | zero =>
    rw [Nat.cast_zero,zero_mul,zero_sub,pow_one]
    apply neg_mem
    simp only [eulerField,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    exact add_mem (Ideal.mul_mem_right _ _ (center_mem p _))
      (Ideal.mul_mem_right _ _ (center_mem p _))
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro b hb c hc
      have e := Ideal.mul_mem_mul (ih hb) hc
      have f := Ideal.mul_mem_mul hb (h c hc)
      rw [← pow_succ] at e
      rw [← pow_add] at f
      rw [Nat.cast_succ,euler_rule T p b c]
      convert add_mem e f using 1
      ring
    · intro b c hb hc
      rw [mul_add,map_add,add_sub_add_comm]
      exact add_mem hb hc

end
end BiranII
