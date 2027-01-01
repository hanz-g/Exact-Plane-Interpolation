import BiranIIComponent
import BiranIIValuation

/-! Proposition 5.1 in formal coordinates. The same linear motion is
    chosen at every degree below q. Beyond q the entire unsampled
    subspace, not a numerical approximation to it, enters the bound. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
  (F : ∀ j, V →ₗ[K] Layer K j) (J : ∀ j, Layer K j →ₗ[K] Z)

def tangentFamily (a b t : K) (ht : t ≠ 0) :=
  turnSeries F J (fun i => binaryMotion (i+1) a b t ht)

variable [FiniteDimensional K V] [CharZero K]
  (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]

theorem formal_collision (q : ℕ) :
    ∃ a b t : K, ∃ ht : t ≠ 0,
      finrank L (ker (genericMap L (tangentFamily F J a b t ht))) ≤
      finrank K (orderFlag F q) + ∑ j ∈ Finset.range q, (outerSize F j - innerSize J j) := by
  obtain ⟨a,b,t,ht,h⟩ := same_motion (ι := Fin q) (d := fun i => i.val+1)
    (fun i => initialSpace F i.val) (fun i => symbolKernel J i.val)
  let g := fun i => binaryMotion (i+1) a b t ht
  refine ⟨a,b,t,ht,?_⟩
  exact (rows_bound F J g L q).trans (special_filter F J g (fun i hi => h ⟨i,hi⟩))

end
end BiranII
