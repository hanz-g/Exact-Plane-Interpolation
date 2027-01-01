import V04PointJetIdealPower
import Mathlib.RingTheory.Localization.AtPrime.Basic

namespace PlanarI.V04.PointJet
open MvPolynomial
noncomputable section

variable {σ F : Type*} [Field F]

instance pointIdeal_isMaximal (a : σ → F) : (pointIdeal a).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (MvPolynomial.eval a)
    (fun t => ⟨C t, MvPolynomial.eval_C t⟩)

abbrev pointLocalRing (a : σ → F) := Localization.AtPrime (pointIdeal a)

/-- True local-ring order, not only formal coordinate polynomials:
the image of p in the affine point's genuine local ring is in the n-th power
of the local maximal ideal iff all translated coefficients of degree < n vanish. -/
theorem mem_local_maximalIdeal_pow_iff (a : σ → F) (n : ℕ) (p : MvPolynomial σ F) :
    algebraMap (MvPolynomial σ F) (pointLocalRing a) p ∈
      IsLocalRing.maximalIdeal (pointLocalRing a) ^ n ↔
        ∀ d : σ →₀ ℕ, d.degree < n → (translate a p).coeff d = 0 := by
  change p ∈ ((IsLocalRing.maximalIdeal (pointLocalRing a)) ^ n).under
      (MvPolynomial σ F) ↔ _
  rw [IsLocalization.AtPrime.under_maximalIdeal_pow (pointIdeal a) (pointLocalRing a) n,
    mem_pointIdeal_pow_iff]

/-- The algebra of affine truncated jets agrees with the local-ring quotient
itself. This is the canonical comparison via localization. -/
def jetQuotientEquivLocal (a : σ → F) (n : ℕ) :
    (MvPolynomial σ F ⧸ pointIdeal a ^ n) ≃ₐ[MvPolynomial σ F]
      pointLocalRing a ⧸ IsLocalRing.maximalIdeal (pointLocalRing a) ^ n :=
  IsLocalization.AtPrime.equivQuotMaximalIdealPow (pointIdeal a) (pointLocalRing a) n

theorem jetQuotientEquivLocal_mk (a : σ → F) (n : ℕ) (p : MvPolynomial σ F) :
    jetQuotientEquivLocal a n (Ideal.Quotient.mk (pointIdeal a ^ n) p) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (pointLocalRing a) ^ n)
        (algebraMap (MvPolynomial σ F) (pointLocalRing a) p) :=
  IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk (pointIdeal a) (pointLocalRing a) n p

end
end PlanarI.V04.PointJet
