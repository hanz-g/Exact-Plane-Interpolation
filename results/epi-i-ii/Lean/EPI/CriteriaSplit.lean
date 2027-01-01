import EPI.CriteriaProjection

/-! Partition the actual list of centers into its two subtypes. Odd
centers below height four are excluded, as in Theorem 10.1. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

variable {K I J : Type*} [Field K] (q : I → Cluster K)

def Heights : Prop := ∀ i, (q i).v.core.even = false → 4 ≤ (q i).v.core.h

theorem opposite (i : Even q) (j : Odd q) : i.val ≠ j.val := by
  intro e
  have a := i.property
  rw [e,j.property.1] at a
  contradiction

def projection : (Even q ⊕ Odd q) → I :=
  Sum.elim Subtype.val Subtype.val

theorem split_bijective (v : Heights q) : Function.Bijective (projection q) := by
  constructor
  · rintro (i|i) (j|j) a
    · exact congrArg _ (Subtype.ext a)
    · exact (opposite q i j a).elim
    · exact (opposite q j i a.symm).elim
    · exact congrArg _ (Subtype.ext a)
  · intro i
    cases h : (q i).v.core.even with
    | false => exact ⟨.inr ⟨i,h,v i h⟩,rfl⟩
    | true => exact ⟨.inl ⟨i,h⟩,rfl⟩

theorem partition [Fintype I] (v : Heights q) (f : I → ℕ) :
    (∑ i, f i) = (∑ i : Even q, f i.val) + ∑ i : Odd q, f i.val := by
  let e := Equiv.ofBijective _ (split_bijective q v)
  rw [← e.sum_comp f,Fintype.sum_sum_type]
  rfl

end
end EPI.Quartet.Criteria
