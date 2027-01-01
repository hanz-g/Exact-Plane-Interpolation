import EPI.EvenTest

/-! The plane and chart consequences of (7.6) plus (9.1). Only
dimensions of systems with fixed directions and ordinary zero conditions
enter the test, including all odd relaxation columns. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap EPI.Plane EPIShared.ActualAtSitesMatrix
namespace Cluster
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [CharZero K]

section
variable {A X V : Type*} [CommRing A] [Algebra K A] [Nonempty X]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (T₀ : Frame K A) (ev : X → A →ₐ[K] K) (D : V →ₗ[K] A)
  (u : J ⊕ I → X) (n : J → ℕ) (q : I → Cluster K)

theorem chart_directions (sep : ∀ a, (∀ x, ev x a = 0) → a = 0)
    (e : Function.Injective (ev ∘ u))
    (h : DirectionTest (singles T₀ ev D u n) q (outer T₀ ev D u)) :
    principalOn (chartEval ev)
      (fun x : Labels J I → X => Function.Injective x ∧
        finrank K (ker (chartJets T₀ ev D (totalWeight n q) x)) =
          finrank K V - jetLength (totalWeight n q)) := by
  obtain ⟨r,g⟩ := choose_for_test (singles T₀ ev D u n) q (outer T₀ ev D u)
  exact chart_gluing T₀ ev D u n (rebase q r) sep e (g.mp h)

end

variable (u : J ⊕ I → K × K) (n : J → ℕ) (q : I → Cluster K) (d : ℕ)

theorem directions_minor (e : Function.Injective u)
    (h : DirectionTest (planeC u n d) q (planeF u d)) :
    FullMinor (totalWeight n q) d := by
  obtain ⟨r,g⟩ := choose_for_test (planeC u n d) q (planeF u d)
  exact gluing_minor u n (rebase q r) d e (g.mp h)

theorem plane_directions (e : Function.Injective u)
    (h : DirectionTest (planeC u n d) q (planeF u d))
    (L : Type*) [Field L] [CharZero L] :
    genericExact L (totalWeight n q) d :=
  (genericExact_iff_fullMinor _ _).mpr (directions_minor u n q d e h)

end Cluster

end
end EPI.Quartet
