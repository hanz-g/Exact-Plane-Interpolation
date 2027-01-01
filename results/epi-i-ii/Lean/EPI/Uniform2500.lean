import EPI.AllDegrees
import EPI.Top2500
import EPI.FiveData.Below.Through8183
import EPI.Range5096

/-! Simultaneous interpolation in all degrees up to multiplicity 2500. -/
namespace EPI.Uniform
open EPI.Sextic EPI.Roster EPI.Roster.Direct EPI.TenSmall
open EPIShared.ActualAtSitesMatrix BiranII Module EPI.Orders
open EPI.MarkedCenter EPI.ChartExtension
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536

theorem through2500 (K : Type*) [Field K] [CharZero K] :
    principalGood (Facts (K:=K) 2500) :=
  common Five.Below.through8183 Five.through5096 Upper.through2500
    (by decide) (by decide) (by decide) K

theorem certified2500 : Ten.Verified 2500 := verified (through2500 ℚ)

theorem hundred790 (m : ℕ) (hm : m ≤ 790) (j : ℕ) :
    Blocks.ExactAll (fun _ : Fin (9^j*100) => m) :=
  Blocks.hundreds_scaled certified2500 (by omega)
    ((Nat.mul_le_mul_left 10 (tri_mono hm)).trans (by decide +kernel)) j


end
end EPI.Uniform
