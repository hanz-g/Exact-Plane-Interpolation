import EPI.ShiftRanks
import EPI.GenericOrder

/-! No geometric assumption enters the seven rank computations.
Passing from this smaller matrix to a bound for the original plane
system is a separate hypothesis, explicitly retained below. -/
namespace EPI.Sextic
open BiranII EPIShared.ActualAtSitesMatrix Sample Module LinearMap
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨Sample.prime⟩

theorem χ_pospart (D m : ℕ) : (χ D m).toNat = tri (D+1) - 10*tri m := by
  rw [χ_nat]
  omega

theorem exact_of_bound (K : Type*) [Field K] [CharZero K] {D m : ℕ}
    {N : ℕ} (h : genericDim (fun _ : Fin 10 => m) (D+1) ≤ N) (t : N ≤ (χ D m).toNat) :
    genericExact K (fun _ : Fin 10 => m) (D+1) := by
  rw [genericExact_iff_primeTest,← genericDim_eq_iff]
  refine le_antisymm (h.trans ?_) (expected_le _ _)
  simpa only [χ_pospart,jetLength,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] using t

namespace Sample
def short (d m : ℤ) := shift (remainder d m).toNat (p d m+1).toNat

noncomputable def nullity (d m : ℤ) : ℕ := finrank F (ker (short d m).mulVecLin)

theorem dim_short (d m : ℤ) :
    nullity d m = (p d m+1).toNat - (short d m).rank := by
  have e := (short d m).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,finrank_pi,Fintype.card_fin] at e
  unfold nullity
  omega

theorem zero_height {d m : ℤ} (a : Strip d m) (hh : h d m = 0) :
    u d m ≤ 0 ∧ min (h d m) (t d m / 2) = 0 ∧
      nullity d m = (χ d m).toNat := by
  have x₀ := a.x_nonneg
  refine ⟨by unfold u;omega,by unfold t;omega,?_⟩
  rw [dim_short]
  rcases a.h_zero hh with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change 4 - (shift 1 4).rank = 0
    rw [rank6]
  · change 7 - (shift 2 7).rank = 0
    rw [rank12]
  · change 10 - (shift 3 10).rank = 1
    rw [rank18]
  · change 13 - (shift 4 13).rank = 3
    rw [rank24]
  · change 16 - (shift 5 16).rank = 6
    rw [rank30]
  · change 3 - (shift 4 3).rank = 0
    rw [rank43]
  · change 6 - (shift 5 6).rank = 0
    rw [rank49]

theorem exact_of_zero_height_comparison (K : Type*) [Field K] [CharZero K] {D m : ℕ}
    (a : Strip D m) (hh : h D m = 0)
    (compare : genericDim (fun _ : Fin 10 => m) (D+1) ≤ nullity D m) :
    genericExact K (fun _ : Fin 10 => m) (D+1) :=
  exact_of_bound K compare (zero_height a hh).2.2.le

end Sample
end EPI.Sextic
