import EPIPaperIIEndpointComparison094

/-!
A supplement to Paper II, Lemma 10.2. The excess of the plane gap over
its minimum is a squared distance from the constant direction. The first
identity needs neither nonzero norm nor nonnegative entries.
-/
namespace EPI.Endpoint
noncomputable section
set_option autoImplicit false
variable {p : ℕ}

theorem plane_gap_distance (a : Fin p → ℝ) :
    let t := ∑ i, a i
    let r := Real.sqrt (∑ i, (a i)^2)
    let s := Real.sqrt (∑ i, (a i+1)^2)
    let q := Real.sqrt p
    (∑ i, (q * a i - r)^2) =
      2*r*q*(r+q+s)*((t+p-s)/2-(t-r)/2-((p:ℝ)-q)/2) := by
  intro t r s q
  have hr : r^2 = ∑ i,(a i)^2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hq : q^2 = p := Real.sq_sqrt (Nat.cast_nonneg _)
  have hs : s^2 = r^2 + 2*t + p := by
    rw [show s^2 = ∑ i, (a i+1)^2 from
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),hr]
    simp only [t,add_sq,mul_one,one_pow,Finset.sum_add_distrib,← Finset.mul_sum]
    simp
  have d : (r+q+s)*((t+p-s)/2-(t-r)/2-((p:ℝ)-q)/2) = r*q-t := by
    nlinarith only [hs,hq]
  rw [mul_assoc (2*r*q),d]
  simp only [sub_sq,mul_pow,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← hr,← hq]
  dsimp only [t]
  ring

/-- For a nonzero vector, the exact excess is proportional to the squared
chord distance from the equal-weight direction. -/
theorem plane_gap_chord (a : Fin p → ℝ) (hr : 0 < Real.sqrt (∑ i, (a i)^2)) :
    let t := ∑ i, a i
    let r := Real.sqrt (∑ i, (a i)^2)
    let s := Real.sqrt (∑ i, (a i+1)^2)
    let q := Real.sqrt p
    (t+p-s)/2-(t-r)/2-((p:ℝ)-q)/2 =
      (r*q * ∑ i, (a i/r - 1/q)^2) / (2*(r+q+s)) := by
  have hp : 0 < p := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    simp at hr
  intro t r s q
  have hr' : 0 < r := hr
  have hq : 0 < q := Real.sqrt_pos.mpr (by exact_mod_cast hp)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have norm : (∑ i, (q * a i - r)^2) =
      (r*q)^2 * ∑ i, (a i/r - 1/q)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_pow]
    congr 1
    field_simp
  have e := plane_gap_distance a
  change (∑ i, (q * a i - r)^2) =
      2*r*q*(r+q+s)*((t+p-s)/2-(t-r)/2-((p:ℝ)-q)/2) at e
  rw [norm] at e
  apply (eq_div_iff (by positivity : 2*(r+q+s) ≠ 0)).mpr
  apply mul_left_cancel₀ (show r*q ≠ 0 by positivity)
  rw [← mul_assoc (r*q) (r*q), ← sq, e]
  ring

theorem plane_gap_eq_iff (a : Fin p → ℝ) :
    let t := ∑ i, a i
    let r := Real.sqrt (∑ i, (a i)^2)
    let s := Real.sqrt (∑ i, (a i+1)^2)
    (t+p-s)/2-(t-r)/2 = ((p:ℝ)-Real.sqrt p)/2 ↔
      ∃ c : ℝ, 0 ≤ c ∧ ∀ i, a i = c := by
  intro t r s
  constructor
  · intro h
    have e := plane_gap_distance a
    dsimp only at e
    change (∑ i, (Real.sqrt p * a i - r)^2) =
      2*r*Real.sqrt p*(r+Real.sqrt p+s)*((t+p-s)/2-(t-r)/2-((p:ℝ)-Real.sqrt p)/2) at e
    rw [h,sub_self,mul_zero,Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg (Real.sqrt p * a i - r))] at e
    refine ⟨r/Real.sqrt p,div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),fun i => ?_⟩
    have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    apply (eq_div_iff (show Real.sqrt p ≠ 0 by positivity)).mpr
    rw [mul_comm]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (e i (Finset.mem_univ i)))
  · rintro ⟨c,hc,h⟩
    have u : a = fun _ => c := funext h
    dsimp only [t,r,s]
    rw [u]
    exact plane_gap_constant p c hc
end
end EPI.Endpoint
