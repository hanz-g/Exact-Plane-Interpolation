import EPI.ConicWitness
import EPI.QuartetEstimate

/-! The disjoint-set tests of §§7–8 suffice. The two conic models
supply the actual polar expansion at every required center. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap Filter EPI.Plane EPIShared.ActualAtSitesMatrix
namespace Cluster
variable {I J : Type*} [Fintype I] [DecidableEq I] [CharZero K]

section
variable {V U : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  [FiniteDimensional K V] [FiniteDimensional K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)

theorem odd_gluing (h : OddTest C q F) :
    ∃ (r : ∀ i, Motion (q i)) (s : I → Scale K),
      ∀ (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L],
        finrank L (ker (genericMap L (raw C q F r s))) =
          finrank K V - (finrank K U + ∑ i, jetLength (q i).v.w) :=
  odd_test C q F h (fun i => polar_directions C q F i)

end

variable [Fintype J]

section
variable {A X V : Type*} [CommRing A] [Algebra K A] [Nonempty X]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (T₀ : Frame K A) (ev : X → A →ₐ[K] K) (D : V →ₗ[K] A)
  (u : J ⊕ I → X) (n : J → ℕ) (q : I → Cluster K)

theorem chart_gluing (sep : ∀ a, (∀ x, ev x a = 0) → a = 0)
    (e : Function.Injective (ev ∘ u))
    (h : OddTest (singles T₀ ev D u n) q (outer T₀ ev D u)) :
    principalOn (chartEval ev)
      (fun x : Labels J I → X => Function.Injective x ∧
        finrank K (ker (chartJets T₀ ev D (totalWeight n q) x)) =
          finrank K V - jetLength (totalWeight n q)) :=
  chart_odd_test T₀ ev D u n q sep e h (fun i => polar_directions _ _ _ i)

end

variable (u : J ⊕ I → K × K) (n : J → ℕ) (q : I → Cluster K) (d : ℕ)

theorem gluing_minor (e : Function.Injective u)
    (h : OddTest (planeC u n d) q (planeF u d)) :
    FullMinor (totalWeight n q) d :=
  odd_minor u n q d e h (fun i => polar_directions _ _ _ i)

theorem plane_gluing (e : Function.Injective u)
    (h : OddTest (planeC u n d) q (planeF u d))
    (L : Type*) [Field L] [CharZero L] :
    genericExact L (totalWeight n q) d :=
  plane_odd_test u n q d e h (fun i => polar_directions _ _ _ i) L

end Cluster

end
end EPI.Quartet
