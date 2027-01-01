import EPI.DirectionsMaximum

/-! The plane form of the odd-cluster rank test with all even maxima
computed from the unaugmented systems. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap EPI.Plane EPIShared.ActualAtSitesMatrix
namespace Cluster
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [CharZero K]
  (u : J ⊕ I → K × K) (n : J → ℕ) (q : I → Cluster K) (d : ℕ)

theorem fixed_bound (e : Function.Injective u) :
    genericDim (totalWeight n q) d ≤ maximum (planeC u n d) q (planeF u d) ∅ ∅ := by
  obtain ⟨r,h,_⟩ := formula (planeC u n d) q (planeF u d)
  have a := (empty_strong (planeC u n d) (rebase q r) (planeF u d)).symm.trans (h ∅)
  exact (Nat.le_add_right _ _).trans ((plane_estimate u n (rebase q r) d e).trans_eq a)

theorem fixed_gluing (e : Function.Injective u)
    (h : FixedTest (planeC u n d) q (planeF u d))
    (L : Type*) [Field L] [CharZero L] :
    genericExact L (totalWeight n q) d :=
  plane_directions u n q d e ((fixed_iff ..).mp h) L

end Cluster

end
end EPI.Quartet
