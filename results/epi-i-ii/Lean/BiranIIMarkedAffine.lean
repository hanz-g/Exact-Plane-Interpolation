import BiranIITowards
import BiranIISections

/-! Use rational functions on actual Rees charts on the affine side,
and homogeneous numerator bounds on the other side. The restrictions
on the intersection are expressed in the common affine coordinates. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K ι : Type*} [Field K] [CharZero K] (L : Type*) [Field L]
  [Algebra K L] [Algebra (planeRing K) L] [IsScalarTower K (planeRing K) L]
  [IsFractionRing (planeRing K) L] (n : ι → ℕ) (q : ι → K × K) (d : ℕ)

def markedAffine : Submodule K L :=
  ⨅ i, onBlowup (L := L) affineEvaluation (q i) (n i)

theorem regular_affine (f : affineFunctions K) :
    toPlaneField K L f ∈ markedAffine L n q ↔ f ∈ affineFat n q := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  rw [markedAffine,Submodule.mem_iInf,affine_fat_iff]
  exact forall_congr' fun i => plane_exceptional (L := L) (q i) (n i) (toRing K f)

theorem marked_extension [Nonempty ι] :
    (affineFat n q).map (toPlaneField K L) = markedAffine L n q := by
  ext z
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact (regular_affine L n q f).mpr hf
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hy := h
  rw [markedAffine,Submodule.mem_iInf] at hy
  obtain ⟨a,_,rfl⟩ := (plane_descent (q i) (n i) z).mp (hy i)
  let f : affineFunctions K := ⟨a.val,a.property⟩
  exact ⟨f,(regular_affine L n q f).mp h,rfl⟩

def bubbleGlobal := markedAffine L n q ⊓ (atInfinity K d).map (toPlaneField K L)

theorem bubble_global :
    finrank K (bubbleGlobal L n q d) = planeDim n q (d+1) := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  have e : (planeCechZero n q d).map (toPlaneField K L) = bubbleGlobal L n q d := by
    ext z
    constructor
    · rintro ⟨f,⟨hf,hg⟩,rfl⟩
      exact ⟨(regular_affine L n q f).mpr hf,⟨f,hg,rfl⟩⟩
    rintro ⟨h,f,hf,rfl⟩
    exact ⟨f,⟨(regular_affine L n q f).mp h,hf⟩,rfl⟩
  rw [← e,← plane_sections]
  exact (Submodule.equivMapOfInjective _ to_field_injective _).symm.finrank_eq

end
end BiranII
