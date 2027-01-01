import EPI.CobleRank

/-! A partition-independent exhaustive search over all ten-bit masks. The proof for each interval uses Lean kernel reduction only. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

def inspect (m : ℕ) := shape m && testMask m

def Sweep (lo hi : ℕ) := ∀ m, lo ≤ m → m < hi → inspect m = true

theorem sweep {lo hi : ℕ} (h : test (fun j => inspect (lo+j)) (hi-lo) = true) :
    Sweep lo hi := by
  intro m l u
  simpa only [Nat.add_sub_of_le l] using test_ok h (m-lo) (by omega)

theorem Sweep.join {lo mid hi : ℕ} (a : Sweep lo mid) (b : Sweep mid hi) : Sweep lo hi := by
  intro m l u
  rcases lt_or_ge m mid with t|t
  · exact a m l t
  exact b m t u

end
end EPI.Incidence.Coble
