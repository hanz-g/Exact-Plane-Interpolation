import EPI.CollisionScale

/-! The invertible row change and local divisions preserve the entire kernel on the generic fiber, including unequal local scales. -/
namespace EPI.Collision
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
  {J : ∀ j, Layer K j →ₗ[K] Z} {k j : ℕ}

variable [FiniteDimensional K V] (L : Type*) [Field L] [Algebra (PowerSeries K) L]

theorem reindex_iff {W : Type*} [AddCommGroup W] [Module K W]
    (E : ℕ → V →ₗ[K] Z) (π : Z →ₗ[K] W) (h : Function.Injective π)
    (u : Fin (finrank K V) → L) :
    genericMap L E u = 0 ↔ genericMap L (fun d => π.comp (E d)) u = 0 := by
  constructor
  · intro h
    funext c
    exact congrFun h (c.comp π)
  · intro hz
    obtain ⟨l,hl⟩ := π.exists_leftInverse_of_injective (ker_eq_bot.mpr h)
    funext c
    have g := congrFun hz (c.comp l)
    change genericMap L E u ((c.comp l).comp π) = 0 at g
    rw [comp_assoc,hl,comp_id] at g
    exact g

variable [IsFractionRing (PowerSeries K) L]

theorem Scale.shift_iff (s : Scale K) {W : Type*} [AddCommGroup W] [Module K W]
    (E : ℕ → V →ₗ[K] Z) (π : Z →ₗ[K] W) (h : ∀ d < j, ∀ x, π (E d x) = 0)
    (u : Fin (finrank K V) → L) :
    genericMap L (fun d => π.comp (s.series E d)) u = 0 ↔
    genericMap L (s.series (fun d => π.comp (E (d+j)))) u = 0 := by
  have nz : algebraMap (PowerSeries K) L
      (PowerSeries.X ^ (j*s.rate) * PowerSeries.C (s.unit^j)) ≠ 0 := by
    intro z
    have z' := IsFractionRing.to_map_eq_zero_iff.mp z
    have nz := (mul_eq_zero.mp z').resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
    exact pow_ne_zero j s.nonzero (PowerSeries.C_injective (nz.trans (map_zero _).symm))
  rw [funext_iff,funext_iff]
  apply forall_congr'
  intro c
  change genericMap L (s.series E) u (c.comp π) = 0 ↔ _ = 0
  rw [generic_apply,generic_apply]
  simp only [s.rescale_row E π h,map_mul,mul_assoc,← Finset.mul_sum] at nz ⊢
  rw [← mul_assoc,mul_eq_zero]
  exact or_iff_right nz

theorem Split.scaled_kernel (s : Split J) (F : ∀ j, V →ₗ[K] Layer K j)
    (a : Scale K) (hk : previous J k = ⊤) :
    ker (genericMap L (a.series (collisionSeries F J))) =
    ker (genericMap L (a.series (s.reduced F k))) := by
  ext u
  rw [mem_ker,mem_ker,reindex_iff L _ (s.collect k) (s.injective hk),
    rows_family_iff,rows_family_iff]
  apply forall_congr'
  intro i
  have e (d : ℕ) : (proj i).comp (a.series (s.reduced F k) d) =
      a.series (fun j => (s.row i.val).comp (collisionSeries F J (j+i.val))) d := by
    unfold Scale.series
    split
    · ext x
      rfl
    · ext x
      rfl
  simp_rw [e]
  exact a.shift_iff L (collisionSeries F J) _ (s.earlier_value F i.val) u

end
end EPI.Collision
