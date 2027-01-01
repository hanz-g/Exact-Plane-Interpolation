import EPI.CubicStep

/-! A simultaneous family of actual surjections. The same ordered points
(1,1), (2,8), … work for all degree and order vectors with
3 max nᵢ ≤ D and Σ nᵢ ≤ 3D. The length of the vector is arbitrary. -/
namespace EPI.Cubic
open BiranII Module LinearMap EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false
variable {r : ℕ} (n : Fin r → ℕ) {D m : ℕ}

theorem jet_prior : jetLength n = jetLength (prior n) + ∑ i, n i := by
  rw [jetLength,jetLength,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold prior
  cases n i with
  | zero => rfl
  | succ k => rw [tri_step,Nat.succ_sub_one];omega

theorem tri_prior (h : 3 ≤ D) : tri (D+1) = 3*D + tri (D-3+1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  have e : 3 + j - 3 + 1 = j + 1 := by omega
  rw [e,show 3+j = j+3 by omega,tri_step (j+3),tri_step (j+2),tri_step (j+1)]
  omega

theorem prior_size (hn : ∀ i, n i ≤ m+1) (hm : 3*(m+1) ≤ D) (hs : ∑ i, n i ≤ 3*D) :
    ∑ i, prior n i ≤ 3*(D-3) := by
  have step (i : Fin r) : (m+1) * prior n i ≤ m * n i := by
    have h := hn i
    unfold prior
    cases he : n i with
    | zero => simp
    | succ j =>
      rw [Nat.succ_sub_one]
      nlinarith
  have h : (m+1) * (∑ i, prior n i) ≤ m * (∑ i, n i) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => step i
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos m)
  refine h.trans ((Nat.mul_le_mul_left _ hs).trans ?_)
  have a : D = D - 3 + 3 := by omega
  nlinarith

theorem step_exact (K : Type*) [Field K] [CharZero K]
    (hD : 3 ≤ D) (hs : ∑ i, n i ≤ 3*D)
    (he : jetLength (prior n) ≤ tri (D-3+1) ∧
      planeExact (prior n) (onCurve K r) (D-3+1)) :
    jetLength n ≤ tri (D+1) ∧ planeExact n (onCurve K r) (D+1) := by
  have h := dimension_bound n D (3*D - ∑ i, n i) K hD (by omega)
  have hh := he.2
  unfold planeExact at hh
  have a := he.1
  rw [hh] at h
  constructor
  · rw [jet_prior,tri_prior hD]
    omega
  · apply le_antisymm _ (space_lower _ _ _)
    rw [jet_prior,tri_prior hD]
    omega

theorem upper_exact_at (K : Type*) [Field K] [CharZero K]
    (hn : ∀ i, n i ≤ m) (hm : 3*m ≤ D) (hs : ∑ i, n i ≤ 3*D) :
    jetLength n ≤ tri (D+1) ∧ planeExact n (onCurve K r) (D+1) := by
  induction m generalizing n D with
  | zero =>
    have h0 (i) : n i = 0 := Nat.eq_zero_of_le_zero (hn i)
    have e : jetLength n = 0 := by simp [jetLength,h0,tri]
    refine ⟨by omega,le_antisymm ?_ (space_lower _ _ _)⟩
    rw [e,Nat.sub_zero,planeDim,← lower_dimension K]
    exact Submodule.finrank_le _
  | succ m ih =>
    apply step_exact n K (by omega) hs
    apply ih
    · intro i
      unfold prior
      have := hn i
      omega
    · omega
    · exact prior_size n hn hm hs

theorem upper_surjective (K : Type*) [Field K] [CharZero K]
    (hn : ∀ i, 3 * n i ≤ D) (hs : ∑ i, n i ≤ 3*D) :
    Function.Surjective (atSites n (onCurve K r) (D+1)) := by
  obtain ⟨a,b⟩ := upper_exact_at n (D := D) (m := D/3) K
    (fun i => by have := hn i;omega) (by omega) hs
  exact space_onto _ _ _ a b

theorem upper_generic (K : Type*) [Field K] [CharZero K]
    (hn : ∀ i, 3 * n i ≤ D) (hs : ∑ i, n i ≤ 3*D) :
    genericExact K n (D+1) :=
  generic_of_one _ (onCurve K r) _ (planeExact_of_surjective (upper_surjective n K hn hs))

end
end EPI.Cubic
