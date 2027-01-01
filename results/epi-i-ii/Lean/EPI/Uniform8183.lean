import EPI.Uniform7517
import EPI.Range8183
import EPI.Top8183
import EPI.QuartetBlocks

/-! Uniform ten-point orders up to 8183 and mixed iterated replacements. -/
namespace EPI.Uniform
open EPI.Sextic EPI.Roster EPI.Roster.Direct EPI.TenSmall
open EPIShared.ActualAtSitesMatrix BiranII Module EPI.Orders
open EPI.MarkedCenter EPI.ChartExtension
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536

theorem through8183 (K : Type*) [Field K] [CharZero K] :
    principalGood (Facts (K:=K) 8183) :=
  common Five.Below.through8183 Five.through8183 Upper.through8183
    (by decide) (by decide) (by decide) K

theorem certified8183 : Ten.Verified 8183 := verified (through8183 ℚ)

theorem family8183 (r i j m : ℕ) (h : 10^r * tri m ≤ tri 8183) :
    Blocks.ExactAll (fun _ : Fin (4^i*(9^j * 10^(r+1))) => m) :=
  Blocks.mixed_family certified8183 r i j h

theorem hundred2587 (m : ℕ) (h : m ≤ 2587) (i j : ℕ) :
    Blocks.ExactAll (fun _ : Fin (4^i*(9^j*100)) => m) :=
  family8183 1 i j m ((Nat.mul_le_mul_left _ (tri_mono h)).trans (by decide +kernel))

theorem thousand817 (m : ℕ) (h : m ≤ 817) (i j : ℕ) :
    Blocks.ExactAll (fun _ : Fin (4^i*(9^j*1000)) => m) :=
  family8183 2 i j m ((Nat.mul_le_mul_left _ (tri_mono h)).trans (by decide +kernel))

theorem tenThousand258 (m : ℕ) (h : m ≤ 258) (i j : ℕ) :
    Blocks.ExactAll (fun _ : Fin (4^i*(9^j*10000)) => m) :=
  family8183 3 i j m ((Nat.mul_le_mul_left _ (tri_mono h)).trans (by decide +kernel))

theorem hundredThousand81 (m : ℕ) (h : m ≤ 81) (i j : ℕ) :
    Blocks.ExactAll (fun _ : Fin (4^i*(9^j*100000)) => m) :=
  family8183 4 i j m ((Nat.mul_le_mul_left _ (tri_mono h)).trans (by decide +kernel))

theorem million25 (m : ℕ) (h : m ≤ 25) (i j : ℕ) :
    Blocks.ExactAll (fun _ : Fin (4^i*(9^j*1000000)) => m) :=
  family8183 5 i j m ((Nat.mul_le_mul_left _ (tri_mono h)).trans (by decide +kernel))

theorem tenMillion7 (m : ℕ) (h : m ≤ 7) (i j : ℕ) :
    Blocks.ExactAll (fun _ : Fin (4^i*(9^j*10000000)) => m) :=
  family8183 6 i j m ((Nat.mul_le_mul_left _ (tri_mono h)).trans (by decide +kernel))

theorem hundredMillion2 (m : ℕ) (h : m ≤ 2) (i j : ℕ) :
    Blocks.ExactAll (fun _ : Fin (4^i*(9^j*100000000)) => m) :=
  family8183 7 i j m ((Nat.mul_le_mul_left _ (tri_mono h)).trans (by decide +kernel))


end
end EPI.Uniform
