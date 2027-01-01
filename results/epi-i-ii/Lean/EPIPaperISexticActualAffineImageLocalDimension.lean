import EPIPaperISexticActualAffineImageFinite
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.Algebra.Polynomial.FieldDivision

/-! Dimension bound on the original actual affine image and each of its local rings. No
assumption on the homogeneous projective image or marks. -/
noncomputable section

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

private theorem krullDim_le_actual_localization {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] :
    ringKrullDim S ≤ ringKrullDim R := by
  let f : PrimeSpectrum S → PrimeSpectrum R := PrimeSpectrum.comap (algebraMap R S)
  have hf : StrictMono f := by
    intro P Q hPQ
    change P.asIdeal < Q.asIdeal at hPQ
    change P.asIdeal.under R < Q.asIdeal.under R
    exact (IsLocalization.orderEmbedding M S).strictMono hPQ
  exact Order.krullDim_le_of_strictMono f hf

private theorem actualSrcA_dim_le : Ring.KrullDimLE 1 (SrcA K) := by
  have hp : Ring.KrullDimLE 1 (Polynomial K) := inferInstance
  have hl : ringKrullDim (Localization.Away (Polynomial.X : Polynomial K)) ≤
      ringKrullDim (Polynomial K) :=
    krullDim_le_actual_localization (Submonoid.powers (Polynomial.X : Polynomial K))
  apply Ring.krullDimLE_iff.mpr
  exact ((ringKrullDim_eq_of_ringEquiv (AChart_gm K)).le.trans hl).trans
    (Ring.krullDimLE_iff.mp hp)

private theorem actualImageFactor_under_bot :
    letI : Algebra (AffineImageRing K) (SrcA K) := (actualImageFactorRing K).toAlgebra
    (⊥ : Ideal (SrcA K)).under (AffineImageRing K) = ⊥ := by
  let : Algebra (AffineImageRing K) (SrcA K) := (actualImageFactorRing K).toAlgebra
  apply le_antisymm _ bot_le
  intro x hx
  change actualImageFactorRing K x ∈ (⊥ : Ideal (SrcA K)) at hx
  apply Ideal.mem_bot.mpr
  exact actualImageFactorRing_injective K ((Ideal.mem_bot.mp hx).trans (map_zero _).symm)

theorem actualAffineImage_nonzero_prime_maximal (P : Ideal (AffineImageRing K))
    (hne : P ≠ ⊥) (hp : P.IsPrime) : P.IsMaximal := by
  let : P.IsPrime := hp
  let : Algebra (AffineImageRing K) (SrcA K) := (actualImageFactorRing K).toAlgebra
  let : Module.Finite (AffineImageRing K) (SrcA K) := actualImageFactorRing_finite K
  let : Ring.KrullDimLE 1 (SrcA K) := actualSrcA_dim_le K
  let : NoZeroDivisors (SrcA K) :=
    Function.Injective.noZeroDivisors (literalRatPointSource K)
      (literalRatPointSource_injective K) (map_zero _) (map_mul _)
  have hbot : (⊥ : Ideal (SrcA K)).under (AffineImageRing K) ≤ P :=
    le_trans (le_of_eq (actualImageFactor_under_bot K)) bot_le
  obtain ⟨Q, _, hQ, hQP⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal (SrcA K)) hbot
  have hQne : Q ≠ ⊥ := by
    intro hb
    apply hne
    calc
      P = Q.under (AffineImageRing K) := hQP.symm
      _ = (⊥ : Ideal (SrcA K)).under (AffineImageRing K) :=
        congrArg (fun I : Ideal (SrcA K) => I.under (AffineImageRing K)) hb
      _ = ⊥ := actualImageFactor_under_bot K
  let : Q.IsMaximal := hQ.isMaximal_of_ne_bot hQne
  have hm : (Q.under (AffineImageRing K)).IsMaximal :=
    Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q
  exact Eq.mp (congrArg Ideal.IsMaximal hQP) hm

theorem actualAffineImage_dimension_le_one :
    Ring.KrullDimLE 1 (AffineImageRing K) :=
  Ring.KrullDimLE.mk₁' (actualAffineImage_nonzero_prime_maximal K)

theorem actualAffineImage_local_dimension_le_one (P : Ideal (AffineImageRing K))
    [P.IsPrime] : Ring.KrullDimLE 1 (Localization.AtPrime P) := by
  apply Ring.krullDimLE_iff.mpr
  exact (krullDim_le_actual_localization (S := Localization.AtPrime P) P.primeCompl).trans
    (Ring.krullDimLE_iff.mp (actualAffineImage_dimension_le_one K))

end EPIPaperISexticProj
