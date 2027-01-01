import EPIPaperISexticOriginalCobleOldArmComplement
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! On the actual original punctured old arm, every natural power of
the pulled total marked ideal has its original unit frame. This does
not construct a positive exceptional twist by multiplying by the ideal. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalCobleOldExceptionalIdeal : (OriginalCobleGluedOldArm K).IdealSheafData :=
  (originalCobleOldCenterIdeal K).comap (originalCobleGluedOldProjection K)

theorem originalCobleOldExceptional_complement :
    (originalCobleOldExceptionalIdeal K).support.compl =
      (originalCobleGluedOldProjection K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K := by
  ext x
  change x ∉ (originalCobleOldExceptionalIdeal K).support ↔
    (originalCobleGluedOldProjection K) x ∈ originalCobleMarkedPlaneComplement K
  rw [originalCobleOldExceptionalIdeal, Scheme.IdealSheafData.support_comap]
  change (originalCobleGluedOldProjection K) x ∉ (originalCobleOldCenterIdeal K).support ↔ _
  exact (congrArg
    (fun V => (originalCobleGluedOldProjection K) x ∈ V)
    (originalCobleOldCenter_complement_eq K)).to_iff

theorem originalCobleOldExceptionalPower_containsOne (t : ℕ) (V : (OriginalCobleGluedOldArm K).Opens)
    (hV : V ≤ (originalCobleGluedOldProjection K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K) :
    1 ∈ ((originalCobleOldExceptionalIdeal K)^t).sections V := by
  apply (Scheme.IdealSheafData.one_mem_sections_iff_le_support_compl _ _).mpr
  by_cases ht : t = 0
  · rw [ht, pow_zero, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top]
    intro x _ hx
    exact hx
  · rw [Scheme.IdealSheafData.support_pow _ t ht, originalCobleOldExceptional_complement K]
    exact hV

def originalCobleOldExceptionalPower_unitFrame (t : ℕ) (V : (OriginalCobleGluedOldArm K).Opens)
    (hV : V ≤ (originalCobleGluedOldProjection K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K) :
    Γ(((originalCobleOldExceptionalIdeal K)^t).sheaf, V) :=
  ((originalCobleOldExceptionalIdeal K)^t).sectionMk 1
    (originalCobleOldExceptionalPower_containsOne K t V hV)

theorem originalCobleOldExceptionalPower_unitFrame_read (t : ℕ)
    (V : (OriginalCobleGluedOldArm K).Opens)
    (hV : V ≤ (originalCobleGluedOldProjection K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K) :
    (((originalCobleOldExceptionalIdeal K)^t).sheafι).app V
      (originalCobleOldExceptionalPower_unitFrame K t V hV) =
        (1 : Γ(OriginalCobleGluedOldArm K, V)) :=
  ((originalCobleOldExceptionalIdeal K)^t).sheafι_app_sectionMk 1
    (originalCobleOldExceptionalPower_containsOne K t V hV)

theorem originalCobleOldExceptionalPower_app_bijective (t : ℕ)
    (V : (OriginalCobleGluedOldArm K).Opens)
    (hV : V ≤ (originalCobleGluedOldProjection K) ⁻¹ᵁ originalCobleMarkedPlaneComplement K) :
    Function.Bijective ((((originalCobleOldExceptionalIdeal K)^t).sheafι).app V) := by
  let I := (originalCobleOldExceptionalIdeal K)^t
  have hOne : 1 ∈ I.sections V := originalCobleOldExceptionalPower_containsOne K t V hV
  refine ⟨I.sheafι_app_injective V, ?_⟩
  intro r
  let a : Γ(OriginalCobleGluedOldArm K, V) := r
  have hr : a ∈ I.sections V := by
    simpa only [mul_one] using (I.sections V).mul_mem_left a hOne
  exact ⟨I.sectionMk a hr, I.sheafι_app_sectionMk a hr⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
