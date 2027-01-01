import EPIPaperICommonConormalEuler

/-! The exact plane count on the positive orthant of the marked lattice. It does not assert nonspeciality. -/
namespace EPI.Incidence.Coble.TwoWeights.Lattice
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Marked hiding X
open BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Normal Cusp
variable {A B D : Div}


theorem raw_count (h : Nonnegative D) :
    Coble.norm D - Kdot D + 2 = 2 * ((tri (D.1.toNat+1) : ℤ) - jetLength (ordersOf D)) := by
  have p (i : Ten) : 2 * (tri (ordersOf D i) : ℤ) = D.2 i ^ 2 + D.2 i := by
    rw [tri_int,ordersOf,Int.toNat_of_nonneg (h.2 i)]
    ring
  have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => p i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at s
  have d : 2 * (tri (D.1.toNat+1) : ℤ) = D.1 ^ 2 + 3*D.1 + 2 := by
    rw [tri_int,Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg h.1]
    ring
  rw [norm_formula,k_formula,jetLength,Nat.cast_sum]
  omega

theorem twice_euler (h : Nonnegative D) :
    2*euler D = Coble.norm D - Kdot D + 2 := by
  have := raw_count h
  unfold euler
  omega

theorem count (h : Nonnegative D) :
    euler D = (tri (D.1.toNat+1) : ℤ) - jetLength (ordersOf D) := by
  have := (twice_euler h).trans (raw_count h)
  omega

end
end EPI.Incidence.Coble.TwoWeights.Lattice
