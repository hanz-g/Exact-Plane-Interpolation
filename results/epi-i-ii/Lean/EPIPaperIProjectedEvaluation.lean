import EPIPaperIMovingSplitPencil

/-! Exactness of the evaluation sequence on the space with a prescribed direction. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]

structure Untwisted (W : Type*) [AddCommGroup W] [Module K W]
    (A : Plane K →ₗ[K] Triple K) where
  dim : finrank K W = 7
  un : Twist K →ₗ[K] W
  ev : W →ₗ[K] Plane K
  surj : Function.Surjective ev
  zero : ∀ v, ev (un v) = 0
  projectedJets : Triple K → W →ₗ[K] Triple K
  compat : ∀ r v, projectedJets r (un v) = projected A r v

namespace Untwisted
variable {A : Plane K →ₗ[K] Triple K} (D : Untwisted W A) (r : Triple K)

theorem full : Function.Surjective (D.projectedJets r) := by
  intro y
  obtain ⟨v,h⟩ := onto A r y
  exact ⟨D.un v,(D.compat r v).trans h⟩

theorem dim_kernel [FiniteDimensional K W] :
    finrank K (ker (D.projectedJets r)) = 4 := by
  have h := (D.projectedJets r).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (D.full r),finrank_top,D.dim] at h
  simp only [Triple,finrank_prod,finrank_self] at h
  omega

theorem evaluate : Function.Surjective (D.ev.domRestrict (ker (D.projectedJets r))) := by
  intro y
  obtain ⟨v,h⟩ := D.surj y
  obtain ⟨w,e⟩ := onto A r (D.projectedJets r v)
  refine ⟨⟨v-D.un w,LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · rw [map_sub,D.compat,e,sub_self]
  change D.ev (v-D.un w) = y
  rw [map_sub,D.zero,sub_zero,h]

end Untwisted

end
end EPI.MovingZero
