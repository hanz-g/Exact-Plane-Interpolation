import EPI.CollisionRows
import BiranIIRowFamily

/-! Full compressed rows give exactly the generic kernel over the fraction field. -/
namespace EPI.Collision
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
  {J : ∀ j, Layer K j →ₗ[K] Z} {k j : ℕ}

namespace Split
variable [FiniteDimensional K V] (s : Split J) (F : ∀ j, V →ₗ[K] Layer K j)
    (L : Type*) [Field L] [Algebra (PowerSeries K) L]

theorem recover (hk : previous J k = ⊤) :
    ker (genericMap L (s.reduced F k)) ≤ ker (genericMap L (collisionSeries F J)) := by
  intro u hu
  rw [mem_ker] at hu ⊢
  have full : genericMap L (fun d => (s.collect k).comp (collisionSeries F J d)) u = 0 := by
    rw [rows_family_iff]
    intro i
    funext c
    change genericMap L (collisionSeries F J) u (c.comp (s.row i.val)) = 0
    have z : genericMap L (fun d => (s.row i.val).comp (collisionSeries F J (d+i.val))) u c = 0 :=
      congrFun hu (c.comp (proj i))
    rw [generic_apply] at z ⊢
    simp only [row_shift _ _ (s.earlier_value F i.val),map_mul,mul_assoc,← Finset.mul_sum,z,mul_zero]
  obtain ⟨l,hl⟩ := (s.collect k).exists_leftInverse_of_injective (ker_eq_bot.mpr (s.injective hk))
  funext c
  have g := congrFun full (c.comp l)
  change genericMap L (collisionSeries F J) u ((c.comp l).comp (s.collect k)) = 0 at g
  rw [comp_assoc,hl,comp_id] at g
  exact g

variable [IsFractionRing (PowerSeries K) L]

theorem reduce (k : ℕ) :
    ker (genericMap L (collisionSeries F J)) ≤ ker (genericMap L (s.reduced F k)) := by
  apply stacked_kernel L (collisionSeries F J)
    (fun (i : Fin k) d => (s.row i.val).comp (collisionSeries F J (d+i.val)))
  exact fun i => shifted_row_kernel L _ _ (s.earlier_value F i.val)

theorem exact_kernel (hk : previous J k = ⊤) :
    ker (genericMap L (collisionSeries F J)) = ker (genericMap L (s.reduced F k)) :=
  le_antisymm (s.reduce F L k) (s.recover F L hk)

theorem obstruction (k : ℕ) :
    finrank L (ker (genericMap L (collisionSeries F J))) + firstRank (s.reduced F k) ≤
      finrank K (ker (s.reduced F k 0)) :=
  le_trans (Nat.add_le_add_right (Submodule.finrank_mono (s.reduce F L k)) _)
    (first_obstruction L _)

end Split

end
end EPI.Collision
