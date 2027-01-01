import BiranIICentralOrder

/-! Cancellation of the exceptional y-coordinate in the exact
directional test. This works independently of local descriptions
of the blowup near the other marked points. -/
namespace BiranII
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K] (p : K × K)

theorem plane_cancel_order (n r : ℕ) (a : planeRing K)
    (h : yMinus p.2 ^ r * a ∈ atPoint (affineEvaluation p) ^ (r+n)) :
    vanishes n p a.val := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨d,c,hc⟩ := (show finitePlane a.val from a.property)
  rw [← hc,← jet_zero_iff]
  funext i
  apply detects_affine
  intro z
  obtain ⟨P,hP,he⟩ := plane_order p h (z,1)
  have e : X^r * planeLine p (z,1) c = P := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_pow,eval_X,planeLine_eval,hc,hP,Subalgebra.coe_mul,
      Subalgebra.coe_pow,Pi.mul_apply,Pi.pow_apply]
    have hy : (yMinus p.2).val (p + t • (z,1)) = t := by
      simp [yMinus,horizontal]
    rw [hy]
  rw [← e,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at he
  rw [← planeLine_coeff p (z,1) c n i]
  exact X_pow_dvd_iff.mp he _ i.isLt

variable {L : Type*} [Field L] [Algebra (planeRing K) L] [IsFractionRing (planeRing K) L]

theorem plane_exceptional (n : ℕ) (a : planeRing K) :
    exceptionalOrder (atPoint (affineEvaluation p)) n (algebraMap (planeRing K) L a)
    ↔ vanishes n p a.val := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  refine ⟨?_,fun h => ideal_exceptional _ (central_order p h)⟩
  intro h
  obtain ⟨r,hr⟩ := pullback_clear h _ (axes_vanish p).2 (y_ne _)
  exact plane_cancel_order p n r a hr

theorem plane_descent (n : ℕ) (z : L) :
    exceptionalOrder (atPoint (affineEvaluation p)) n z ↔
      ∃ a : planeRing K, vanishes n p a.val ∧ algebraMap (planeRing K) L a = z := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  constructor
  · intro h
    obtain ⟨a,rfl⟩ := blowup_extension p z (exceptional_regular h)
    exact ⟨a,(plane_exceptional (L := L) p n a).mp h,rfl⟩
  rintro ⟨a,h,rfl⟩
  exact (plane_exceptional p n a).mpr h

end
end BiranII
