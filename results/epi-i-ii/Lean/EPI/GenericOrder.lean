import EPI.GenericDim
import EPI.NativeSections

/-! The universal minimal dimension is monotone in the order filtration.
Maximal rank can equivalently be tested on this integer. -/
namespace EPIShared.ActualAtSitesMatrix
open BiranII Module LinearMap EPI.PolynomialJet
noncomputable section
set_option autoImplicit false
variable {ι K : Type*} [Field K] {n m : ι → ℕ} (d : ℕ)

theorem ker_anti (p : ι → K × K) (h : n ≤ m) :
    ker (atSites m p d) ≤ ker (atSites n p d) := by
  intro c hc
  rw [mem_ker,atSites_iff_ideal] at hc ⊢
  exact fun i => Ideal.pow_le_pow_right (h i) (hc i)

theorem planeDim_anti (p : ι → K × K) (h : n ≤ m) :
    planeDim m p d ≤ planeDim n p d :=
  Submodule.finrank_mono (ker_anti d p h)

variable [Fintype ι]

theorem genericDim_anti (h : n ≤ m) :
    genericDim m d ≤ genericDim n d := by
  obtain ⟨p,_,hp⟩ := minimum_exists ℚ n d
  exact (genericDim_le m p d).trans ((planeDim_anti d p h).trans_eq hp)

theorem expected_le (n : ι → ℕ) : tri d - jetLength n ≤ genericDim n d := by
  obtain ⟨p,_,hp⟩ := minimum_exists ℚ n d
  exact (space_lower n p d).trans_eq hp

theorem rank_at_min (p : ι → K × K) (h : planeDim n p d = genericDim n d) :
    finrank K (range (atSites n p d)) = genericRank n d :=
  le_antisymm (rank_le_genericRank _ _ _) ((genericDim_iff _ _ _).mp h)

theorem genericDim_eq_iff (n : ι → ℕ) :
    genericDim n d = tri d - jetLength n ↔ PrimeTest n d := by
  rw [← genericExact_iff_primeTest (K := ℚ)]
  constructor
  · intro h
    obtain ⟨p,_,hp⟩ := minimum_exists ℚ n d
    exact generic_of_one _ p _ (hp.trans h)
  · intro h
    obtain ⟨p,_,hp⟩ := generic_witness h
    exact le_antisymm ((genericDim_le n p d).trans_eq hp) (expected_le _ _)

end
end EPIShared.ActualAtSitesMatrix
