import EPI.EvenPlane

/-! An upper bound without the odd test or nef hypotheses. This is the maximum over raised even
centers in the second assertion of Corollary 10.3. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap SplitPencil
namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)

variable [Fintype I] [DecidableEq I]

variable [CharZero K]

theorem one_maximum [FiniteDimensional K V] :
    ∃ u : Arrangement q, k C (rebase q u) F = corner C q F := by
  obtain ⟨u,h⟩ := simultaneous_maximum q (D:=Unit) (A:=fun _ => V) (B:=fun _ => U)
    (fun _ => C) (fun _ => F)
  exact ⟨u,h ()⟩

open EPI.Plane EPIShared.ActualAtSitesMatrix
variable {J : Type*} [Fintype J] (u : J ⊕ I → K × K) (n : J → ℕ) (d : ℕ)

theorem plane_corner (e : Function.Injective u) :
    genericDim (totalWeight n q) d ≤ corner (planeC u n d) q (planeF u d) := by
  obtain ⟨r,h⟩ := one_maximum (planeC u n d) q (planeF u d)
  exact (Nat.le_add_right _ _).trans ((plane_estimate u n (rebase q r) d e).trans_eq h)

end Cluster

end
end EPI.Quartet
