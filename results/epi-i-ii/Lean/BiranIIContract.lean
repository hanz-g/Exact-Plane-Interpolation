import BiranIISmoothOpen
import BiranIIStalkPower
import Mathlib.RingTheory.Localization.Ideal

/-! Localization preserves and reflects all vanishing orders at
    marked points lying on the chosen principal open. -/
namespace BiranII
noncomputable section
universe u
variable {K A B : Type u} [Field K] [CommRing A] [CommRing B] [Algebra K A]
  [Algebra K B] [Algebra A B] [IsScalarTower K A B]

def contractPoint (A : Type u) [CommRing A] [Algebra K A] [Algebra A B]
    [IsScalarTower K A B] (q : B →ₐ[K] K) : A →ₐ[K] K :=
  q.comp (Algebra.algHom K A B)

theorem contract_injective (c : A) [IsLocalization.Away c B] :
    Function.Injective (contractPoint (K := K) (B := B) A) :=
  fun _ _ h => IsLocalization.algHom_ext (Submonoid.powers c) h

theorem contract_nonzero (c : A) [IsLocalization.Away c B] (q : B →ₐ[K] K) :
    contractPoint A q c ≠ 0 :=
  ((IsLocalization.map_units B (⟨c,Submonoid.mem_powers _⟩ :
    Submonoid.powers c)).map q).ne_zero

theorem contracted_power (c : A) [IsLocalization.Away c B] (q : B →ₐ[K] K)
    (a : A) (n : ℕ) :
    algebraMap A B a ∈ atPoint q ^ n ↔ a ∈ atPoint (contractPoint A q) ^ n := by
  have h : (atPoint (contractPoint A q)).map (algebraMap A B) = atPoint q := by
    have eg : atPoint (contractPoint A q) = (atPoint q).under A := by
      ext s
      rw [mem_atPoint,Ideal.mem_under,mem_atPoint]
      rfl
    rw [eg,IsLocalization.map_under (Submonoid.powers c)]
  rw [← h,← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers c)]
  constructor
  · rintro ⟨s,⟨j,rfl⟩,hs⟩
    rw [mul_comm] at hs
    exact cancel_unit_power (contractPoint A q) (b := c^j) (by rw [map_pow];exact pow_ne_zero _ (contract_nonzero c q)) n a hs
  intro ha
  exact ⟨1,one_mem _,by rwa [one_mul]⟩

end
end BiranII
