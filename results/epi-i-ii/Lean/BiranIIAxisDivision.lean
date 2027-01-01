import BiranIIAxisVanish

/-! A formal axis condition implies divisibility to every finite order. -/
namespace BiranII
open Module
noncomputable section
variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  (T : Frame K A) (p : A →ₐ[K] K)

theorem axis_reduction (h : cotangentIdentity T p) {n : ℕ} (hn : n ≠ 0)
    {a b : A} (e : a ∈ atPoint p ^ n) (g : T.Y a-centerFun p T.x*b ∈ atPoint p ^ n) :
    ∃ c, a-centerFun p T.x*c ∈ atPoint p ^ (n+1) := by
  let d := algebraMap K A (n:K)⁻¹
  have u : d*(n:A) = 1 := by
    unfold d
    rw [← map_natCast (algebraMap K A),← map_mul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn),map_one]
  have i := euler_mod T p h n e
  have j := Ideal.mul_mem_mul (center_mem p T.y) g
  rw [← pow_succ'] at j
  have k := Ideal.mul_mem_left _ d (add_mem i j)
  refine ⟨d*(T.X a + centerFun p T.y*b),?_⟩
  have v : a-centerFun p T.x*(d*(T.X a + centerFun p T.y*b)) =
      d*(((n:A)*a-eulerField T p a)+centerFun p T.y*(T.Y a-centerFun p T.x*b)) := by
    simp only [eulerField,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    calc
      _ = d*(n:A)*a-centerFun p T.x*(d*(T.X a + centerFun p T.y*b)) := by rw [u,one_mul]
      _ = _ := by ring
  rw [v]
  exact k

theorem axis_division (h : cotangentIdentity T p) (n : ℕ) {a : A}
    (ha : chartMove T p (0,1) a = 0) :
    ∃ c, a-centerFun p T.x*c ∈ atPoint p ^ n := by
  induction n generalizing a with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      refine ⟨0,?_⟩
      rw [mul_zero,sub_zero,pow_one,mem_atPoint,← chart_origin T p (0,1),ha,map_zero]
    obtain ⟨b,hb⟩ := ih ha
    have e : chartMove T p (0,1) (a-centerFun p T.x*b) = 0 := by
      rw [map_sub,map_mul,axis_vanish_x,ha,zero_mul,sub_zero]
    obtain ⟨z,hz⟩ := ih (axis_closed T p e)
    obtain ⟨c,hc⟩ := axis_reduction T p h hn hb hz
    exact ⟨b+c,by rwa [mul_add,← sub_sub]⟩
end
end BiranII
