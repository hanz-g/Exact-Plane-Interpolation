import EPI.QuartetPolar

/-! Odd gluing in characteristic zero, conditional only on the local
polar witness and the disjoint rank inequalities. The result concerns
the original jets over a fraction field, with an exact dimension. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision EPI.Matching LinearMap Filter
namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)
  [DecidableEq I]

variable [Fintype I] [FiniteDimensional K V] [FiniteDimensional K U] [CharZero K]

theorem odd_rates (h : OddTest C q F)
    (g : ∀ i : Odd q, ∀ᶠ t in cofinite, PolarAt C q F i t) :
    ∃ (r : ∀ i, Motion (q i)) (a : Odd q → K), (∀ i, a i ≠ 0) ∧
      min (k C q F) (z C q F) ≤ finrank K (range (differential C q F r a)) := by
  obtain ⟨x,p,cx,_,hp,⟨l,u,w⟩⟩ := odd_directions C q F h g
  obtain ⟨r,v,f,e,A,B⟩ := combine_expansions C q F hp
  have b := Polar.from_jets e A B l u w
  have nz : ∀ᶠ t : K in cofinite, t ≠ 0 := (Set.finite_singleton 0).compl_mem_cofinite
  obtain ⟨t,y,t0⟩ := (b.and nz).exists
  refine ⟨r t,fun i => t^(capacity q i-x i),fun _ => pow_ne_zero _ t0,?_⟩
  exact cx.2.1.symm.trans_le y

theorem odd_test (h : OddTest C q F)
    (g : ∀ i : Odd q, ∀ᶠ t in cofinite, PolarAt C q F i t) :
    ∃ (r : ∀ i, Motion (q i)) (s : I → Scale K),
      ∀ (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L],
        finrank L (ker (genericMap L (raw C q F r s))) =
          finrank K V - (finrank K U + ∑ i, jetLength (q i).v.w) := by
  obtain ⟨r,a,ha,w⟩ := odd_rates C q F h g
  exact ⟨r,speeds q a ha,fun L _ _ _ => exact_of_differential C q F r a ha L w⟩

end Cluster

end
end EPI.Quartet
