import BiranIISimultaneousIff
import BiranIICechRees

/-! Family of affine charts indexed exactly by neighbourhood,
    centre and local exceptional coordinate. -/
namespace BiranII
noncomputable section
variable {K A L ι : Type*} [Field K] [CommRing A] [Algebra K A]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
  [IsFractionRing A L] (x : ι → A →ₐ[K] K) (n : ι → ℕ)

abbrev isolatedLabel :=
  {t : ι × A × A // isolates x t.1 t.2.1 ∧ t.2.2 ∈ atPoint (x t.1) ∧ t.2.2 ≠ 0}

def isolatedChart (t : isolatedLabel x) : CoefficientChart K L :=
  ⟨(localRees (atPoint (x t.val.1)) t.val.2.2 t.val.2.1 L).toSubmodule.restrictScalars K,
    (1 : L) / (algebraMap A L t.val.2.2) ^ n t.val.1, div_ne_zero one_ne_zero
      (pow_ne_zero _ fun e => t.property.2.2 (IsFractionRing.to_map_eq_zero_iff.mp e))⟩

universe u
theorem isolated_legs {K A : Type u} {L ι : Type*} [Field K] [CommRing A] [Algebra K A]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
    [IsFractionRing A L] (x : ι → A →ₐ[K] K) (n : ι → ℕ) (z : L) :
    z ∈ legSections (isolatedChart x n) ↔ simultaneousOrder x n z := by
  rw [mem_legs]
  constructor
  · intro h i s hs f hf hf'
    have e := h ⟨(i,s,f),hs,hf,hf'⟩
    change z * (1 / (algebraMap A L f)^n i) ∈ localRees (atPoint (x i)) f s L at e
    rwa [← mul_div_assoc,mul_one] at e
  rintro h ⟨⟨i,s,f⟩,hs,hf,hf'⟩
  change z * (1 / (algebraMap A L f)^n i) ∈ localRees (atPoint (x i)) f s L
  rw [← mul_div_assoc,mul_one]
  exact h i s hs f hf hf'

end
end BiranII
