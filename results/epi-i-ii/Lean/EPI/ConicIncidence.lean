import EPI.ConicAxes

/-! Relate a pair of homogeneous terms and incidence equations to the
actual marked ideals used by the base cases of the recursion. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

def passes (a : K × K) (p q : R K) : Prop :=
  eval (markCoordinate a) p + eval (markCoordinate a) q = 0

theorem passes.mem (h : passes a p q) : p+q ∈ markedIdeal a ^ 1 := by
  rw [pow_one,MarkedCenter.vanishes,map_add]
  exact h

theorem pencil (h : IsHomogeneous p 2) (k : IsHomogeneous q 1)
    (ha : passes a p q) (hb : passes b p q) (hc : passes c p q) (hd : passes d p q) :
    Pencil a b c d p q :=
  ⟨_,⟨ha.mem,hb.mem,hc.mem,hd.mem⟩,terms_hom h k⟩

theorem triangle_lift (h : IsHomogeneous p 2) (k : IsHomogeneous q 1)
    (ha : passes a p q) (hb : passes b p q) (hc : passes c p q) :
    Lift a b c d 0 0 p q := by
  exact ⟨_,⟨ha.mem,hb.mem,hc.mem,by simp⟩,terms_hom h k⟩

theorem Pencil.star (h : Pencil a b c d p q) (l : IsHomogeneous f 1)
    (z : eval (markCoordinate a) f = 0) : Lift a b c d 1 0 (f*p) (f*q) := by
  obtain ⟨g,r,s⟩ := h
  have hf := (MarkedCenter.vanishes a f).mpr z
  refine ⟨f*g,⟨?_,Ideal.mul_mem_left _ _ r.two,Ideal.mul_mem_left _ _ r.three,
    Ideal.mul_mem_left _ _ r.four⟩,?_⟩
  · rw [pow_succ']
    exact Ideal.mul_mem_mul hf r.one
  · have e := (linear_terms l).mul s
    rw [zero_mul,add_zero] at e
    exact e

theorem Lift.cmul {e : ℕ} (h : Lift a b c d e m p u) (z : K) :
    Lift a b c d e m (C z*p) (C z*u) := by
  simpa only [smul_eq_C_mul] using h.smul z

end
end EPI.Quartet.Conic
