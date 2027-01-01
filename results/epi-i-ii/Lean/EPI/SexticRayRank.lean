import EPI.SexticRayTests

/-! A direct dimension calculation on the residual cubic. The upper
bound uses two evaluations and the lower bound only the original eight jets. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap EPI.Plane EPIShared.ActualAtSitesMatrix
namespace Sextic
variable {p q r : K × K} {i j n : ℕ}

variable (K : Type*) [Field K]

def observe (p : K × K) : R K →ₗ[K] K :=
  (aeval (markCoordinate p)).toLinearMap

theorem observe_zero (p : K × K) (f : R K) :
    observe K p f = 0 ↔ f ∈ markedIdeal p := by
  rw [MarkedCenter.vanishes,observe,AlgHom.toLinearMap_apply,aeval_eq_eval]

def observeTwo : ordinary K 3 2 1 →ₗ[K] K × K :=
  ((observe K (atTime (A K) (middle K) 2)).prod
    (observe K (atTime (A K) (last K) 2))).domRestrict _

theorem eight : jetLength (weights 2 1) = 8 := by decide +kernel

theorem lo : 2 ≤ finrank K (ordinary K 3 2 1) := by
  let u := atSites (weights 2 1) (marks K) 4
  have h := u.finrank_range_add_finrank_ker
  rw [lower_dimension] at h
  have v : finrank K (LinearMap.range u) ≤ finrank K (Targets K (weights 2 1)) :=
    Submodule.finrank_le _
  rw [BiranII.target_dimension,eight] at v
  rw [ordinary,system_dimension]
  change 2 ≤ finrank K (ker u)
  rw [show tri 4 = 10 from rfl] at h
  omega

theorem cubic_dim [CharZero K] : finrank K (ordinary K 3 2 1) = 2 := by
  have e : Function.Injective (observeTwo K) := by
    rw [← ker_eq_bot]
    apply eq_bot_iff.mpr
    intro g hg
    rw [mem_ker] at hg
    change (observe K (atTime (A K) (middle K) 2) g.val,
      observe K (atTime (A K) (last K) 2) g.val) = ((0:K),0) at hg
    rw [Prod.mk.injEq,observe_zero,observe_zero] at hg
    exact Subtype.ext (residual_cubic g.property hg.1 hg.2)
  refine le_antisymm ?_ (lo K)
  have h := finrank_le_finrank_of_injective e
  simpa using h

end Sextic

end
end EPI.Quartet
