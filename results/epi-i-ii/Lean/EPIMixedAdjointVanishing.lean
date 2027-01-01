import EPIMixedResidualIdentities
import EPIPaperIAdjointSmallObstruction
import EPI.CobleHigh

/-! A direct replacement for surface vanishing in I §4.4, via the ordinary plane obstruction. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail (r α β Z U ell0 floorSum)
open Filter Topology
open EPI.Incidence.Coble EPI.Incidence.Marked TwoWeights Cusp FastCurve
variable {D : Div} {P : Powers} {z : ℚ}

open BiranII Module EPIShared.ActualAtSitesMatrix EPI.Quartet.Criteria
local notation "sqD" => EPI.Incidence.Coble.norm
variable {K : Type*} [Field K] {v : Ten → K × K} {Q : Div}

theorem adjoint_degree (u : Nonnegative Q) :
    (Q-canonical).1 = Q.1.toNat + (3:ℤ) ∧
    ∀ i, (Q-canonical).2 i = (above (ordersOf Q) i:ℤ) := by
  simp [canonical,above,ordersOf,Int.toNat_of_nonneg u.1,
    Int.toNat_of_nonneg (u.2 _)]

theorem adjoint_big (u : Nonnegative Q) (b : 0 < sqD (Q-canonical)) :
    normSq (above (ordersOf Q)) < (Q.1.toNat+3)^2 := by
  obtain ⟨d,w⟩ := adjoint_degree u
  rw [norm_formula,d,sub_pos] at b
  simp only [w] at b
  unfold normSq
  exact_mod_cast b

def NonnegativeIntersections (v : Ten → K × K) (A : Div) :=
  ∀ ⦃R⦄, Effective v R → 0 ≤ pair A R

theorem adjoint_onto [Infinite K] (i : Function.Injective v) (u : Nonnegative Q)
    (b : 0 < sqD (Q-canonical)) (n : NonnegativeIntersections v (Q-canonical)) :
    Function.Surjective (atSites (ordersOf Q) v (Q.1.toNat+1)) := by
  by_contra h
  obtain ⟨f,hf,_,_,e,_,g,_,_,_,a⟩ := EPI.Adjoint.small_of_failure i (adjoint_big u b) h
  let R : Div := (f.totalDegree,fun j => e j)
  have x : Effective v R := by
    refine ⟨Int.natCast_nonneg _,f,mem_sections.mpr ⟨by simp [R],?_⟩,hf⟩
    simpa only [R,ordersOf,Int.toNat_natCast] using g
  have t := n x
  obtain ⟨d,w⟩ := adjoint_degree u
  rw [pair,d,sub_nonneg] at t
  simp only [w,R] at t
  apply a.not_ge
  unfold product
  exact_mod_cast t

theorem adjoint_sections [Infinite K] (i : Function.Injective v) (u : Nonnegative Q)
    (b : 0 < sqD (Q-canonical)) (n : NonnegativeIntersections v (Q-canonical)) :
    (finrank K (sections v Q):ℤ) = euler Q := by
  have t := (atSites (ordersOf Q) v (Q.1.toNat+1)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (adjoint_onto i u b n),finrank_top,target_dimension,
    lower_dimension] at t
  have e : jetLength (ordersOf Q) + finrank K (sections v Q) = tri (Q.1.toNat+1) := by
    rw [sections,EPI.PolynomialJet.system_dimension]
    exact t
  have p := cost_exact Q u.2
  have q := cast_tri (Q.1.toNat+1)
  rw [Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg u.1] at q
  rw [euler,norm_formula,k_formula]
  have r : (Q.1+1)*(Q.1+1+1) = Q.1^2 + 3*Q.1 + 2 := by ring
  omega

end
end EPI.Mixed
