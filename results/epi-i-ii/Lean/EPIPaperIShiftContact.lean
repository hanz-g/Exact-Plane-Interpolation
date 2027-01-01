import EPIPaperIEffectiveShift

/-! Euler comparison after translating an arbitrary positive-count system by k copies of an effective class. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix Filter Topology
noncomputable section
set_option autoImplicit false
variable {ι : Type*} [Fintype ι] {K L : Type*} [Field K] [Field L] {p : ι → K × K}
  {m b : ι → ℕ} {d t k : ℕ} {w y : ι → ℝ} {ε : ℝ → ℝ}

theorem shifted_length (m b : ι → ℕ) (k : ℕ) :
    2*jetLength (fun i => m i+k*b i) =
    2*jetLength m + k*(k*∑ i, b i ^ 2) + k*(∑ i, (2*m i+1)*b i) := by
  rw [jet_double,jet_double]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem translated_contact (l : 0 < planeDim b p (d+1))
    (hm : jetLength m < tri (t+1)) (hk : 0 < k)
    (h : planeExact (fun i => m i+k*b i) p (t+k*d+1)) :
    k*∑ i, b i ^ 2 + ∑ i, (2*m i+1)*b i ≤ k*d^2 + (2*t+3)*d := by
  have f := (space_lower m p (t+1)).trans (power_shift l m t k)
  unfold planeExact at h
  rw [h] at f
  have g := Nat.mul_le_mul_left 2 (show tri (t+1)+jetLength (fun i => m i+k*b i) ≤
      tri (t+k*d+1)+jetLength m by omega)
  rw [Nat.left_distrib,Nat.left_distrib,tri_double,tri_double,shifted_length] at g
  have r : (t+k*d+1)*(t+k*d+1+1) =
      (t+1)*(t+1+1) + k*(k*d^2+(2*t+3)*d) := by ring
  rw [r] at g
  apply (Nat.mul_le_mul_left_iff hk).mp
  rw [Nat.left_distrib k (k*_)]
  omega

end
end EPI.Directional
