import EPI.Uniform4500
import EPI.Range6907
import EPI.Top6907
import EPI.QuartetBlocks

/-! Uniform ten-point orders up to 6907 and mixed iterated replacements. -/
namespace EPI.Uniform
open EPI.Sextic EPI.Roster EPI.Roster.Direct EPI.TenSmall
open EPIShared.ActualAtSitesMatrix BiranII Module EPI.Orders
open EPI.MarkedCenter EPI.ChartExtension
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536

theorem through6907 (K : Type*) [Field K] [CharZero K] :
    principalGood (Facts (K:=K) 6907) :=
  common Five.Below.through8183 Five.through6907 Upper.through6907
    (by decide) (by decide) (by decide) K

theorem certified6907 : Ten.Verified 6907 := verified (through6907 ℚ)

theorem family6907 (r i j m : ℕ) (h : 10^r * tri m ≤ tri 6907) :
    Blocks.ExactAll (fun _ : Fin (4^i*(9^j * 10^(r+1))) => m) :=
  Blocks.mixed_family certified6907 r i j h

theorem hundred2183 (m : ℕ) (h : m ≤ 2183) (i j : ℕ) :
    Blocks.ExactAll (fun _ : Fin (4^i*(9^j*100)) => m) :=
  family6907 1 i j m ((Nat.mul_le_mul_left _ (tri_mono h)).trans (by decide +kernel))

theorem million21 (m : ℕ) (h : m ≤ 21) (i j : ℕ) :
    Blocks.ExactAll (fun _ : Fin (4^i*(9^j*1000000)) => m) :=
  family6907 5 i j m ((Nat.mul_le_mul_left _ (tri_mono h)).trans (by decide +kernel))


end
end EPI.Uniform
