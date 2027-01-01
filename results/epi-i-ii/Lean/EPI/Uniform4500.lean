import EPI.Uniform2500
import EPI.Top4500
import EPI.FiniteCopies

/-! All degrees at ten points and derived examples of the finite replacement theorem. -/
namespace EPI.Uniform
open EPI.Sextic EPI.Roster EPI.Roster.Direct EPI.TenSmall
open EPIShared.ActualAtSitesMatrix BiranII Module EPI.Orders
open EPI.MarkedCenter EPI.ChartExtension
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536

theorem through4500 (K : Type*) [Field K] [CharZero K] :
    principalGood (Facts (K:=K) 4500) :=
  common Five.Below.through8183 Five.through5096 Upper.through4500
    (by decide) (by decide) (by decide) K

theorem certified4500 : Ten.Verified 4500 := verified (through4500 ℚ)

theorem family4500 (r j m : ℕ) (h : 10^r * tri m ≤ tri 4500) :
    Blocks.ExactAll (fun _ : Fin (9^j * 10^(r+1)) => m) :=
  Blocks.decimal_scaled certified4500 r j h

theorem million13 (m : ℕ) (h : m ≤ 13) :
    Blocks.ExactAll (fun _ : Fin 1000000 => m) :=
  family4500 5 0 m ((Nat.mul_le_mul_left _ (tri_mono h)).trans (by decide +kernel))

theorem hundred1422 (m : ℕ) (h : m ≤ 1422) (j : ℕ) :
    Blocks.ExactAll (fun _ : Fin (9^j*100) => m) :=
  family4500 1 j m ((Nat.mul_le_mul_left _ (tri_mono h)).trans (by decide +kernel))


end
end EPI.Uniform
