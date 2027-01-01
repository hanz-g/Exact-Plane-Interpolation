import EPIPaperISequenceCone
import EPIPaperIStripCriterion

/-! I, §9. One angular estimate controls the equal system above
one multiplicity threshold and all systems outside the open strip.
No finite rank certificates are used in the reduction. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix Filter Topology
noncomputable section
set_option autoImplicit false
variable {K L : Type*} [Field K] [Field L] {P : Fin 10 → K × K}
  {m : Fin 10 → ℕ} {d : ℕ} {x w : Fin 10 → ℝ} {r : ℝ} {U : Set (Fin 10 → ℝ)}
open EPI.TenSmall EPI.Ten.Nagata EPI.Sextic EPI.Ten

theorem equal_radius (m : ℕ) : radius (realOrders (orders m)) = (m:ℝ)*Real.sqrt 10 := by
  have g := radius_nonneg (realOrders (orders m))
  apply (sq_eq_sq₀ g (by positivity)).mp
  simp [radius_sq,realOrders,orders,mul_pow,Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num),
    mul_comm]

theorem equal_direction {m : ℕ} (h : 0 < m) :
    unitOrder (realOrders (orders m)) = equalUnit := by
  funext i
  have j : (m:ℝ) ≠ 0 := by positivity
  rw [unitOrder,equal_radius,equalUnit]
  change (m:ℝ) / ((m:ℝ)*Real.sqrt 10) = 1/Real.sqrt 10
  field_simp

def exactAfter (M : ℕ) :=
  ∀ m ≥ M, ∀ d : ℕ, genericDim (orders m) (d+1) = (χ d m).toNat

theorem equal_large (h : asymptoticCone L U) (a : equalUnit ∈ U) :
    ∃ M : ℕ, exactAfter M := by
  obtain ⟨R,g⟩ := h.2 {equalUnit} isCompact_singleton (Set.singleton_subset_iff.mpr a)
  obtain ⟨r,j⟩ := exists_nat_gt R
  refine ⟨r+1,fun m b d => ?_⟩
  have l : 0 < m := by omega
  have v : R ≤ radius (realOrders (orders m)) := by
    rw [equal_radius]
    apply (j.le.trans (Nat.cast_le.mpr (show r ≤ m by omega))).trans
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.le_sqrt_of_sq_le (by norm_num))
  obtain ⟨p,_,e⟩ := generic_witness (g (orders m) (fun _ => l) v (equal_direction l) d)
  rw [χ_pospart,← length_eq]
  exact le_antisymm ((genericDim_le _ p _).trans_eq e) (expected_le _ _)

theorem sequence_reduction (s : sequenceRank equalUnit) :
    ∃ M : ℕ, exactAfter M ∧ Cofinal ∧
      (AllEqual ↔ ∀ d m : ℕ, m < M → Strip d m →
        genericDim (orders m) (d+1) ≤ (χ d m).toNat) := by
  obtain ⟨U,a,h⟩ := (equal_cone_iff ℚ).mp s
  obtain ⟨M,e⟩ := equal_large h a
  refine ⟨M,e,cofinal_of_asymptotic M e,fun g d m _ _ => (g d m).le,fun b => ?_⟩
  refine strip_iff_all.mp fun d m l => ?_
  rcases lt_or_ge m M with r|r
  · exact b d m r l
  exact (e m r d).le

end
end EPI.Directional
