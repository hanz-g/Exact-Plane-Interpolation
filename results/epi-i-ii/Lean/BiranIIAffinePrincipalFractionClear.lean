import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! One denominator-clearing calculation between the two actual principal
coefficient rings and their fixed common fraction field. -/
namespace BiranII.AffinePrincipalFractionClear
universe u v w z
set_option autoImplicit false
noncomputable section

variable {A : Type u} [CommRing A] [IsDomain A]
variable (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K]

def principalFractionMap (s : A) (hs : s ≠ 0)
    (B : Type w) [CommRing B] [Algebra A B] [IsLocalization.Away s B] : B →ₐ[A] K :=
  Localization.mapToFractionRing K (Submonoid.powers s) B
    (powers_le_nonZeroDivisors_of_noZeroDivisors hs)

private theorem principalFractionMap_mk (s : A) (hs : s ≠ 0)
    (B : Type w) [CommRing B] [Algebra A B] [IsLocalization.Away s B] (a : A) (n : ℕ) :
    principalFractionMap K s hs B (IsLocalization.mk' B a (Submonoid.pow s n)) =
      algebraMap A K a / algebraMap A K (s ^ n) := by
  unfold principalFractionMap
  rw [Localization.mapToFractionRing_apply]
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  have hne : algebraMap A K (s ^ n) ≠ 0 :=
    fun h => pow_ne_zero n hs ((IsFractionRing.injective A K) (h.trans (map_zero _).symm))
  exact (mul_div_cancel₀ _ hne).symm

/-- Clearing a power of the second actual principal parameter sends a
fraction on D(s*t) into the native coefficient image on D(s). -/
theorem actual_principal_fraction_clear_other
    (s t : A) (hs : s ≠ 0) (ht : t ≠ 0)
    (B : Type w) [CommRing B] [Algebra A B] [IsLocalization.Away s B]
    (C : Type z) [CommRing C] [Algebra A C] [IsLocalization.Away (s * t) C]
    (c : C) :
    ∃ n : ℕ, (t ^ n) • principalFractionMap K (s * t) (mul_ne_zero hs ht) C c ∈
      (principalFractionMap K s hs B).range := by
  obtain ⟨a,⟨d,⟨n,rfl⟩⟩,rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (s * t)) c
  refine ⟨n,IsLocalization.mk' B a (Submonoid.pow s n),?_⟩
  change principalFractionMap K s hs B (IsLocalization.mk' B a (Submonoid.pow s n)) =
    (t ^ n) • principalFractionMap K (s * t) (mul_ne_zero hs ht) C
      (IsLocalization.mk' C a (Submonoid.pow (s * t) n))
  simp only [principalFractionMap_mk, Algebra.smul_def, map_pow, map_mul, mul_pow]
  have hsK : algebraMap A K s ≠ 0 := fun h => hs
    ((IsFractionRing.injective A K) (h.trans (map_zero _).symm))
  have htK : algebraMap A K t ≠ 0 := fun h => ht
    ((IsFractionRing.injective A K) (h.trans (map_zero _).symm))
  field_simp [hsK,htK]

end
end BiranII.AffinePrincipalFractionClear
