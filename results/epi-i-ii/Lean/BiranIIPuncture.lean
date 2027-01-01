import BiranIIPlaneRing
import BiranIIPullback

/-! Hartogs extension on the punctured affine plane via just two
principal open charts with coordinates x-a and y-b. -/
namespace BiranII
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [Infinite K] (p : K × K)

omit [Infinite K] in
theorem axes_vanish :
    xMinus p.1 ∈ atPoint (affineEvaluation p) ∧
    yMinus p.2 ∈ atPoint (affineEvaluation p) :=
  ⟨(mem_atPoint _).mpr (sub_self _),(mem_atPoint _).mpr (sub_self _)⟩

theorem crossed_fraction (a b : planeRing K) (i j : ℕ)
    (h : a * xMinus p.1 ^ j = b * yMinus p.2 ^ i) :
    ∃ c : planeRing K, c * yMinus p.2 ^ i = a := by
  let Q := (X - C p.1)^j
  let s := List.replicate i p.2
  have hx : (xMinus p.1 ^ j).val = alongX Q := by
    rw [Subalgebra.coe_pow]
    funext w
    simp only [xMinus,alongX,Q,Pi.pow_apply,eval_pow,eval_sub,eval_X,eval_C]
  have hy : (yMinus p.2 ^ i).val = crossDenom s := by
    rw [Subalgebra.coe_pow]
    simp [s,crossDenom,yMinus]
  have he : a.val * alongX Q = b.val * crossDenom s := by
    rw [← hx,← hy]
    exact congrArg Subtype.val h
  obtain ⟨F,hF,e,_⟩ := extend_grid Q (pow_ne_zero _ (X_sub_C_ne_zero _)) s
    a.property b.property he
  refine ⟨⟨F,hF⟩,Subtype.ext ?_⟩
  change F * (yMinus p.2 ^ i).val = a.val
  rw [hy,e]

variable {L : Type*} [Field L] [Algebra (planeRing K) L] [IsFractionRing (planeRing K) L]

theorem puncture_extension (z : L) (i j : ℕ) (a b : planeRing K)
    (ha : z * (algebraMap (planeRing K) L (yMinus p.2))^i = algebraMap (planeRing K) L a)
    (hb : z * (algebraMap (planeRing K) L (xMinus p.1))^j = algebraMap (planeRing K) L b) :
    ∃ c : planeRing K, algebraMap (planeRing K) L c = z := by
  have h : a * xMinus p.1 ^ j = b * yMinus p.2 ^ i := by
    apply IsFractionRing.injective (planeRing K) L
    rw [map_mul,map_mul,map_pow,map_pow,← ha,← hb,mul_right_comm]
  obtain ⟨c,hc⟩ := crossed_fraction p a b i j h
  have hy : algebraMap (planeRing K) L (yMinus p.2) ≠ 0 :=
    fun e => y_ne p.2 (IsFractionRing.to_map_eq_zero_iff.mp e)
  refine ⟨c,mul_right_cancel₀ (pow_ne_zero i hy) ?_⟩
  rw [ha,← map_pow,← map_mul,hc]

theorem blowup_extension (z : L) (h : onCharts (atPoint (affineEvaluation p)) z) :
    ∃ c : planeRing K, algebraMap (planeRing K) L c = z := by
  obtain ⟨hx,hy⟩ := axes_vanish p
  obtain ⟨i,a,_,ha⟩ := chart_fraction _ _ hy (y_ne _) (h _ hy (y_ne _))
  obtain ⟨j,b,_,hb⟩ := chart_fraction _ _ hx (x_ne _) (h _ hx (x_ne _))
  exact puncture_extension p z i j a b ha hb

end
end BiranII
