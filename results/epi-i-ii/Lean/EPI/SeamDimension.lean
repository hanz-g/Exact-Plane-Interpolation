import EPI.SeamLayers

/-! Exact dimensions in the whole tower. Restriction to the sextic gives 23 directions after the first value has been specified. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image

open EPIShared.ActualAtSitesMatrix

theorem impose (v : Ten → K × K) (n : ℕ) :
    h0 v (layer n 0) ≤ h0 v (layer n 1) + 1 := by
  let M : sections v (layer n 0) →ₗ[K] K :=
    (aeval (markCoordinate (v 0))).toLinearMap.domRestrict _
  have j (p : LinearMap.ker M) : p.val.val ∈ sections v (layer n 1) := by
    obtain ⟨d,t⟩ := mem_sections.mp p.val.property
    refine mem_sections.mpr ⟨d,fun i => ?_⟩
    by_cases z : i = 0
    · subst i
      apply mem_one.mpr
      have r : M p.val = 0 := p.property
      change aeval (markCoordinate (v 0)) p.val.val = 0 at r
      rwa [aeval_eq_eval] at r
    simpa [ordersOf,layer,systemClass,z] using t i
  let B : LinearMap.ker M →ₗ[K] sections v (layer n 1) :=
    ((sections v (layer n 0)).subtype.comp (LinearMap.ker M).subtype).codRestrict _ j
  have y : Function.Injective B := fun _ _ l => Subtype.ext (Subtype.ext (congrArg (fun q : sections v (layer n 1) => q.val) l))
  have q := LinearMap.finrank_le_finrank_of_injective y
  have t := M.finrank_range_add_finrank_ker
  have a := (LinearMap.range M).finrank_le
  rw [finrank_self] at a
  rw [h0_eq (layer_nonneg ..),h0_eq (layer_nonneg ..)]
  omega

theorem start (v : Ten → K × K) : h0 v (layer 0 0) ≤ 3 := by
  have t := rank_add_planeDim (ordersOf (layer 0 0)) v 2
  rw [h0_eq (layer_nonneg ..),sections,system_dimension]
  exact (Nat.le_add_left _ _).trans t.le

variable [CharZero K] [IsAlgClosed K]

theorem next (e : FieldOfDefinition →+* K) (n : ℕ) :
    h0 (site (point e)) (layer (n+1) 1) ≤ h0 (site (point e)) (layer n 0) + 23 := by
  obtain ⟨_,j,p⟩ := marked_equation e
  have t := j.restrict_le (sites_injective e) p (layer (n+1) 1)
  rw [peel_h0 _ _ (by decide : 1 ≤ 2),meet] at t
  exact t

theorem dimension (e : FieldOfDefinition →+* K) (n : ℕ) :
    h0 (site (point e)) (layer n 0) = 24*n+3 := by
  apply le_antisymm _ (lower _ _)
  induction n with
  | zero => exact start _
  | succ n h =>
    have := next e n
    have := impose (site (point e)) (n+1)
    omega

theorem simple_dimension (e : FieldOfDefinition →+* K) (n : ℕ) :
    h0 (site (point e)) (layer (n+1) 1) = 24*(n+1)+2 := by
  have t := next e n
  have h := impose (site (point e)) (n+1)
  rw [dimension] at h t
  omega

end
end EPI.Incidence.Coble.Seam
