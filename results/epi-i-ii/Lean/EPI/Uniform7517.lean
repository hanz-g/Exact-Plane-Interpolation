import EPI.Uniform6907
import EPI.Range7517
import EPI.Top7517
import EPI.QuartetBlocks

/-! Uniform ten-point orders up to 7517 and mixed iterated replacements. -/
namespace EPI.Uniform
open EPI.Sextic EPI.Roster EPI.Roster.Direct EPI.TenSmall
open EPIShared.ActualAtSitesMatrix BiranII Module EPI.Orders
open EPI.MarkedCenter EPI.ChartExtension
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536

theorem through7517 (K : Type*) [Field K] [CharZero K] :
    principalGood (Facts (K:=K) 7517) :=
  common Five.Below.through8183 Five.through7517 Upper.through7517
    (by decide) (by decide) (by decide) K

theorem certified7517 : Ten.Verified 7517 := verified (through7517 ℚ)

theorem family7517 (r i j m : ℕ) (h : 10^r * tri m ≤ tri 7517) :
    Blocks.ExactAll (fun _ : Fin (4^i*(9^j * 10^(r+1))) => m) :=
  Blocks.mixed_family certified7517 r i j h

theorem hundred2376 (m : ℕ) (h : m ≤ 2376) (i j : ℕ) :
    Blocks.ExactAll (fun _ : Fin (4^i*(9^j*100)) => m) :=
  family7517 1 i j m ((Nat.mul_le_mul_left _ (tri_mono h)).trans (by decide +kernel))

theorem million23 (m : ℕ) (h : m ≤ 23) (i j : ℕ) :
    Blocks.ExactAll (fun _ : Fin (4^i*(9^j*1000000)) => m) :=
  family7517 5 i j m ((Nat.mul_le_mul_left _ (tri_mono h)).trans (by decide +kernel))


end
end EPI.Uniform
