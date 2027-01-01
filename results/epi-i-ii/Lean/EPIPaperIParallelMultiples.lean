import EPIPaperISupportingDirection

/-! Any multiple from the second on has expected dimension zero for
positive integral classes of square zero and positive canonical degree.
Just one exact multiple rules out effectivity, on any number of marks. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix Filter Topology
noncomputable section
set_option autoImplicit false
variable {ι : Type*} [Fintype ι] {K L : Type*} [Field K] [Field L] {p : ι → K × K}
  {m b : ι → ℕ} {d t : ℕ} {w y : ι → ℝ} {U : Set (ι → ℝ)}

theorem null_expected (sq : ∑ i, (b i)^2 = d^2) (can : 3*d < ∑ i, b i)
    {k : ℕ} (hk : 2 ≤ k) :
    tri (k*d+1) ≤ jetLength (fun i => k*b i) := by
  have q : 3*(k*d)+k ≤ ∑ i, k*b i := by
    rw [← Finset.mul_sum,show 3*(k*d)+k=k*(3*d+1) by ring]
    exact Nat.mul_le_mul_left k can
  have g : 2*tri (k*d+1) ≤ 2*jetLength (fun i => k*b i) := by
    rw [tri_double,jet_double]
    simp only [mul_add,mul_one,← pow_two,Finset.sum_add_distrib,mul_pow,← Finset.mul_sum,sq]
    rw [← Finset.mul_sum] at q
    nlinarith
  omega

theorem parallel_arithmetic (hw : radius w = 1) (s : 3 < ∑ i, w i)
    (hd : 0 < d) (e : realOrders b = (d : ℝ) • w) :
    (∑ i, (b i)^2 = d^2) ∧ 3*d < ∑ i, b i := by
  have r : radius (realOrders b) = (d:ℝ) := by
    rw [e,radius_smul,hw,mul_one,abs_of_nonneg (Nat.cast_nonneg _)]
  have a := (radius_sq (realOrders b)).symm.trans (congrArg (fun z : ℝ => z^2) r)
  have t : 3*(d:ℝ) < ∑ i, realOrders b i := by
    rw [e,show ∑ i, ((d:ℝ) • w) i = (d:ℝ)*∑ i, w i by
      rw [Finset.mul_sum];rfl,mul_comm]
    exact mul_lt_mul_of_pos_left s (by exact_mod_cast hd)
  unfold realOrders at a t
  exact ⟨by exact_mod_cast a, by exact_mod_cast t⟩

theorem exact_null_multiple (v : ∀ n D, planeDim n p D = genericDim n D)
    (sq : ∑ i, (b i)^2 = d^2) (can : 3*d < ∑ i, b i)
    {k : ℕ} (hk : 2 ≤ k) (x : genericExact L (fun i => k*b i) (k*d+1)) :
    planeDim b p (d+1) = 0 := by
  by_contra! z
  have h := Nat.pos_of_ne_zero z
  have u : 0 < planeDim (fun i => k*b i) p (k*d+1) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      PlaneProduct.product (fun _ : Fin k => b) (fun _ => d) (fun _ => h)
  obtain ⟨P,_,g⟩ := generic_witness x
  have le := u.trans_le ((v _ _).le.trans ((genericDim_le _ P _).trans_eq g))
  have j := null_expected sq can hk
  omega

end
end EPI.Directional
