import EPI.CollisionMany
import EPI.QuartetCollision

/-! At each tangent point the row of order j in the homogeneous
collision series carries an extra factor (ξ tᵃ)ʲ. Remove it on the generic
fiber even when the parameter varies between centers. -/
namespace EPI.Collision
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
  {J : ∀ j, Layer K j →ₗ[K] Z} {k j : ℕ}

variable {ι : Type*} [Fintype ι] [FiniteDimensional K V]
    (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    (s : Scale K) (F : ∀ j, V →ₗ[K] Layer K j) (n : ι → ℕ) (p : ι → K × K)

theorem unshift_jets :
    ker (genericMap L (s.series (collisionSeries F (layerAt n p)))) =
    ker (genericMap L (s.series (movingJet F n p))) := by
  ext u
  rw [mem_ker,mem_ker,rows_family_iff,rows_family_iff]
  apply forall_congr'
  intro i
  rw [rows_family_iff,rows_family_iff]
  apply forall_congr'
  intro j
  have early : ∀ d < j.val, ∀ x, jetPart n i j (collisionSeries F (layerAt n p) d x) = 0 :=
    fun d h x => high_jet (p i) h (F d x)
  have e (d : ℕ) :
      (proj j).comp ((proj i).comp (s.series (movingJet F n p) d)) =
      s.series (fun r => (jetPart n i j).comp
        (collisionSeries F (layerAt n p) (r+j.val))) d := by
    unfold Scale.series
    split
    · rfl
    · rfl
  simp_rw [e]
  exact s.shift_iff L (collisionSeries F (layerAt n p)) _ early u

end
end EPI.Collision
