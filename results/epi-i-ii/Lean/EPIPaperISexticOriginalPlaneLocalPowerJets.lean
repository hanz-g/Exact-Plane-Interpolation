import EPIPaperISexticOriginalY0PlaneLocalCore
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! At the actual ambient plane mark, the localization preserves the
positive-order polynomial jet quotients, on the same ring classes.
The statements use the original residue kernel, not a replacement point. -/
noncomputable section
namespace EPIPaperISexticProj

universe u
variable (K : Type u) [Field K] (a : K) (ha : IsUnit a)

theorem literalOriginalY0PlanePointIdeal_isMaximal :
    (literalOriginalY0PlanePointIdeal K a ha).IsMaximal := by
  let r := literalOriginalY0PlaneResidue K a ha
  have h : Function.Surjective r := fun c =>
    ⟨MvPolynomial.C c, actualAffineImageParamRead_scalar K a ha c⟩
  exact RingHom.ker_isMaximal_of_surjective r h

def literalOriginalY0PlaneLocalPowEquiv (k : ℕ) :
    (AffPlane K ⧸ (literalOriginalY0PlanePointIdeal K a ha)^k) ≃ₐ[AffPlane K]
      (LiteralOriginalY0PlaneLocal K a ha ⧸
        (IsLocalRing.maximalIdeal (LiteralOriginalY0PlaneLocal K a ha))^k) :=
  let _ : (literalOriginalY0PlanePointIdeal K a ha).IsMaximal :=
    literalOriginalY0PlanePointIdeal_isMaximal K a ha
  IsLocalization.AtPrime.equivQuotMaximalIdealPow (literalOriginalY0PlanePointIdeal K a ha)
    (LiteralOriginalY0PlaneLocal K a ha) k

theorem literalOriginalY0PlaneLocalPowEquiv_mk (k : ℕ) (f : AffPlane K) :
    literalOriginalY0PlaneLocalPowEquiv K a ha k
      (Ideal.Quotient.mk ((literalOriginalY0PlanePointIdeal K a ha)^k) f) =
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal (LiteralOriginalY0PlaneLocal K a ha))^k)
        (algebraMap (AffPlane K) (LiteralOriginalY0PlaneLocal K a ha) f) := by
  let _ : (literalOriginalY0PlanePointIdeal K a ha).IsMaximal :=
    literalOriginalY0PlanePointIdeal_isMaximal K a ha
  exact IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk
    (literalOriginalY0PlanePointIdeal K a ha) (LiteralOriginalY0PlaneLocal K a ha) k f

end EPIPaperISexticProj
