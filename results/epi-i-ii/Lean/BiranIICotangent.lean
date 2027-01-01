import BiranIIEuler

/-! It suffices for x,y to generate the cotangent space; the
    first-order Euler identity is then automatic. -/
namespace BiranII
open Module
noncomputable section
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  (T : Frame K A) (p : A →ₐ[K] K)

def cotangentSpan : Prop :=
  ∀ a ∈ atPoint p, ∃ b c : A, a - (centerFun p T.x * b + centerFun p T.y * c) ∈ atPoint p ^ 2

theorem euler_square {a : A} (ha : a ∈ atPoint p ^ 2) :
    eulerField T p a ∈ atPoint p ^ 2 := by
  have ge (b : A) : eulerField T p b ∈ atPoint p := by
    simp only [eulerField,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    exact add_mem (Ideal.mul_mem_right _ _ (center_mem p _))
      (Ideal.mul_mem_right _ _ (center_mem p _))
  rw [sq] at ha ⊢
  refine Submodule.mul_induction_on ha ?_ ?_
  · intro b hb c hc
    rw [euler_rule T p b c]
    exact add_mem (Ideal.mul_mem_mul (ge b) hc) (Ideal.mul_mem_mul hb (ge c))
  · intro b c hb hc
    rw [map_add]
    exact add_mem hb hc

theorem euler_generator {a : A} (ha : a ∈ atPoint p) (he : eulerField T p a = a) (b : A) :
    a*b - eulerField T p (a*b) ∈ atPoint p ^ 2 := by
  have g : eulerField T p b ∈ atPoint p := by
    simp only [eulerField,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    exact add_mem (Ideal.mul_mem_right _ _ (center_mem p _))
      (Ideal.mul_mem_right _ _ (center_mem p _))
  rw [sq,euler_rule T p a b,he,← sub_sub,sub_self,zero_sub]
  exact neg_mem (Ideal.mul_mem_mul ha g)

theorem cotangent_euler (h : cotangentSpan T p) : cotangentIdentity T p := by
  intro a ha
  obtain ⟨b,c,hu⟩ := h a ha
  have x : eulerField T p (centerFun p T.x) = centerFun p T.x := by
    simp [eulerField,centerFun,derivation_constant T.X T.hx,derivation_constant T.Y T.hy,T.xx,T.yx]
  have y : eulerField T p (centerFun p T.y) = centerFun p T.y := by
    simp [eulerField,centerFun,derivation_constant T.X T.hx,derivation_constant T.Y T.hy,T.xy,T.yy]
  have e := sub_mem hu (euler_square T p hu)
  have u := euler_generator T p (center_mem p T.x) x b
  have v := euler_generator T p (center_mem p T.y) y c
  rw [map_sub,map_add] at e
  convert add_mem e (add_mem u v) using 1
  ring
end
end BiranII
