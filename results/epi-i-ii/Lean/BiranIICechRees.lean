import BiranIICechZero

/-! Affine Rees charts for every incidence of a marked point.
    For a chart without marks, keep one ordinary coefficient chart. -/
namespace BiranII
open Module
noncomputable section
variable {K A L ι : Type*} [Field K] [CommRing A] [Algebra K A] [Field L]
  [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]

def ordinaryCoefficient (K A : Type*) [Field K] [CommRing A] [Algebra K A] [Algebra K L]
    [Algebra A L] [IsScalarTower K A L] (v : L) (hv : v ≠ 0) : CoefficientChart K L :=
  ⟨LinearMap.range (fieldEmbedding K A L),v,hv⟩

abbrev exceptionalLabel (p : ι → A →ₐ[K] K) :=
  {t : ι × A // t.2 ∈ atPoint (p t.1) ∧ t.2 ≠ 0}

def exceptionalCoefficient (p : ι → A →ₐ[K] K) (n : ι → ℕ) (v : L) (hv : v ≠ 0)
    (t : exceptionalLabel p) : CoefficientChart K L :=
  ⟨(reesChart (atPoint (p t.val.1)) t.val.2 L).toSubmodule.restrictScalars K,
    v / (algebraMap A L t.val.2) ^ n t.val.1, div_ne_zero hv
      (pow_ne_zero _ fun e => t.property.2 (IsFractionRing.to_map_eq_zero_iff.mp e))⟩

theorem exceptional_legs (p : ι → A →ₐ[K] K) (n : ι → ℕ) (v : L) (hv : v ≠ 0) (z : L) :
    z ∈ legSections (exceptionalCoefficient p n v hv) ↔
      ∀ i, exceptionalOrder (atPoint (p i)) (n i) (z*v) := by
  rw [mem_legs]
  constructor
  · intro h i f hf hf'
    rw [mul_div_assoc]
    exact h ⟨(i,f),hf,hf'⟩
  rintro h ⟨⟨i,f⟩,hf,hf'⟩
  have e := h i f hf hf'
  rw [mul_div_assoc] at e
  exact e

end
end BiranII
