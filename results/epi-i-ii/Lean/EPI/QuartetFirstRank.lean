import EPI.QuartetRates

/-! The obstruction for the scaled original collision is controlled by
the sum of the individual maps on the fixed kernel and cokernel. -/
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
  (r : ∀ i, Motion (q i))
  [DecidableEq I]

variable [Fintype I] (a : Odd q → K) (h : ∀ i, a i ≠ 0)

def differential :=
  ∑ i : Odd q, a i • contribution C q F r i

private theorem compose_weighted_sum {A B D E : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup D] [Module K D] [AddCommGroup E] [Module K E]
    {ι : Type*} [Fintype ι] (u : A →ₗ[K] B) (v : D →ₗ[K] E)
    (m : ι → B →ₗ[K] D) (b : ι → K) :
    (∑ i, b i • v.comp ((m i).comp u)) = (v.comp (∑ i, b i • m i)).comp u := by
  apply LinearMap.ext
  intro x
  rw [comp_apply,comp_apply,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    by rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul];rfl

theorem differential_sum :
    differential C q F r a =
      ((range (T C q F 0)).mkQ.comp (aligned C q F r (speeds q a h) 1)).comp
        (ker (T C q F 0)).subtype := by
  rw [derivative_sum]
  exact compose_weighted_sum (ker (T C q F 0)).subtype (range (T C q F 0)).mkQ
    (part q F r U) a

theorem first_eq :
    firstRank (aligned C q F r (speeds q a h)) = finrank K (range (differential C q F r a)) := by
  rw [differential_sum C q F r a h,range_comp,Submodule.range_subtype]
  unfold firstRank firstRow
  rw [aligned_zero]
  rfl

variable [FiniteDimensional K V] [FiniteDimensional K U]

theorem maximal_of_differential (L : Type*) [Field L] [Algebra (PowerSeries K) L]
    [IsFractionRing (PowerSeries K) L]
    (e : min (k C q F) (z C q F) ≤ finrank K (range (differential C q F r a))) :
    finrank L (ker (genericMap L (raw C q F r (speeds q a h)))) ≤
      finrank K V - (finrank K U + ∑ i, jetLength (q i).v.w) := by
  have t := aligned_obstruction C q F r (speeds q a h) L
  rw [first_eq C q F r a h] at t
  have y : k C q F + (finrank K U + ∑ i, jetLength (q i).v.w) = finrank K V + z C q F :=
    dimension C q F
  omega

end Cluster


open EPI.Leading EPI.Collision EPI.Matching LinearMap Filter
namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)
  (r : ∀ i, Motion (q i))
  [DecidableEq I]

variable [Fintype I] [FiniteDimensional K V] [FiniteDimensional K U]

theorem exact_of_differential (a : Odd q → K) (h : ∀ i, a i ≠ 0)
    (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    (e : min (k C q F) (z C q F) ≤ finrank K (range (differential C q F r a))) :
    finrank L (ker (genericMap L (raw C q F r (speeds q a h)))) =
      finrank K V - (finrank K U + ∑ i, jetLength (q i).v.w) := by
  refine le_antisymm (maximal_of_differential C q F r a h L e) ?_
  have l := fraction_lower L (raw C q F r (speeds q a h)) le_rfl
  have t : finrank K (U × (∀ i, Targets K (q i).v.w)) =
      finrank K U + ∑ i, jetLength (q i).v.w := by
    rw [Module.finrank_prod,finrank_pi_fintype]
    exact congrArg (finrank K U + ·) (Finset.sum_congr rfl fun i _ => target_dimension K _)
  rw [t] at l
  omega

end Cluster

end
end EPI.Quartet
