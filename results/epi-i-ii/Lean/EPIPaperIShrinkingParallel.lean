import EPIPaperIShrinkingTests

/-! I.14.1. At a nonpositive intersection, one fixed shift forces equality of the entire weight vectors. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix Filter Topology
noncomputable section
set_option autoImplicit false
variable {ι : Type*} [Fintype ι] {K L : Type*} [Field K] [Field L] {p : ι → K × K}
  {m b : ι → ℕ} {d t k : ℕ} {w y : ι → ℝ} {ε : ℝ → ℝ}

theorem Shrinking.parallel (h : Shrinking p w ε) (v : ∀ i, 0 < w i)
    (s : radius w = 1) (g : Tendsto (fun R => R*ε R) atTop atTop)
    (e : 0 < planeDim b p (d+1)) (l : (d:ℝ) ≤ ∑ i, w i*b i) :
    realOrders b = (d:ℝ) • w := by
  obtain ⟨t,a,f⟩ := ((inward_eventually v).and
    (h.translates v s g (fun i => shiftSize b d*b i))).exists
  exact contact_equal s l (square_of_shift a s l e (f (t+shiftSize b d*d)))

theorem Shrinking.parallel_empty (h : Shrinking p w ε) (v : ∀ i, 0 < w i)
    (s : radius w = 1) (g : ∀ R, 0 < R → 0 ≤ ε R) (l : 3 < ∑ i, w i)
    (hd : 0 < d) (a : realOrders b = (d:ℝ) • w) : planeDim b p (d+1) = 0 := by
  obtain ⟨M,q⟩ := h
  obtain ⟨j,u⟩ := exists_nat_gt M
  let k := j+2
  have hk : 2 ≤ k := by unfold k;omega
  have e : 0 < (k:ℝ)*d := by positivity
  have r : realOrders (fun i => k*b i) = ((k:ℝ)*d) • w := by
    rw [mul_smul,← a]
    funext i
    simp only [realOrders,Nat.cast_mul,Pi.smul_apply,smul_eq_mul]
  have z : ∀ i, 0 < k*b i := by
    intro i
    have y : 0 < realOrders (fun i => k*b i) i := by
      rw [r,Pi.smul_apply,smul_eq_mul]
      exact mul_pos e (v i)
    unfold realOrders at y
    exact_mod_cast y
  obtain ⟨b₀,b₁⟩ := along_ray s e
  have f := q _ z (by
    rw [r,b₀]
    apply u.le.trans
    exact_mod_cast (show j ≤ k*d from (show j ≤ k by unfold k;omega).trans
      (Nat.le_mul_of_pos_right k hd))) (by
    rw [r,b₀,b₁,sub_self]
    simpa [radius] using g ((k:ℝ)*d) e) (k*d)
  obtain ⟨sq,can⟩ := parallel_arithmetic s l hd a
  have n := null_expected sq can hk
  by_contra! ne
  have c := Nat.pos_of_ne_zero ne
  have z₀ : 0 < planeDim (fun i => k*b i) p (k*d+1) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      PlaneProduct.product (fun _ : Fin k => b) (fun _ => d) (fun _ => c)
  unfold planeExact at f
  omega

end
end EPI.Directional
