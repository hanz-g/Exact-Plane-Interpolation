import BiranIIPuncture
import BiranIIMulSeries

/-! The directional test at an affine point is forced by every
power of its ordinary maximal ideal. -/
namespace BiranII
open Polynomial
noncomputable section
variable {K : Type*} [Field K] (p : K × K)

theorem order_one {a : planeRing K} (h : a ∈ atPoint (affineEvaluation p)) :
    vanishes 1 p a.val := by
  have e := vanishes_power (show finitePlane a.val from a.property)
    (show a.val p = 0 from h) 1
  rwa [pow_one] at e

theorem plane_order {a : planeRing K} {n : ℕ}
    (h : a ∈ atPoint (affineEvaluation p) ^ n) : vanishes n p a.val := by
  induction n generalizing a with
  | zero =>
    have h₀ : finitePlane a.val := a.property
    obtain ⟨d,c,hc⟩ := h₀
    rw [← hc]
    exact fun w => ⟨planeLine p w c,planeLine_eval p w c,by simp⟩
  | succ n ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h ?_ ?_
    · intro a ha b hb
      exact sum_vanishing (ih ha) (order_one p hb) le_rfl
    · intro a b ha hb
      exact vanishes_add ha hb

theorem central_expansion {a : planeRing K} {d : ℕ} {c : Lower K d} (h : planeValue c = a.val) :
    a = ∑ i : Fin d, ∑ j : Fin (i.val+1),
      algebraMap K (planeRing K) (truncatedJet p d d c i j) *
      xMinus p.1 ^ j.val * yMinus p.2 ^ j.rev.val := by
  apply Subtype.ext
  funext z
  change affineEvaluation z a = affineEvaluation z _
  rw [map_sum]
  simp only [map_sum,map_mul,map_pow,AlgHom.commutes]
  change a.val z = planeValue (truncatedJet p d d c) (z-p)
  rw [translated_value,h,add_comm p,sub_add_cancel]

end
end BiranII
