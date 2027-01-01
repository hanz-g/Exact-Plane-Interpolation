import EPIPaperISexticActualAffineImageDirectNonregular
import EPIPaperISexticActualE0AlgebraicSpecialization

/-! This uses the exact original ten marked image primes and the already
verified common characteristic-zero lift. It does not identify the entire
singular locus, the global projective image, or the type of any singularity. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem imagePoint_nonregular (i : ActualE0PairIndex) :
    ¬ IsRegularLocalRing (Localization.AtPrime (imagePoint K i).asIdeal) := by
  let a : K := EPI.Roster.embed K (EPI.Roster.model.left i)
  let r : K := EPI.Roster.embed K (EPI.Roster.model.quotient i.1)
  let ua : IsUnit a :=
    EPI.Roster.model.left_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i
  let ub : IsUnit (r*a) :=
    EPI.Roster.model.ratio_right_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i
  let p : PrimeSpectrum (AffineImageRing K) :=
    ⟨actualAffineE0PointIdeal K a ua, inferInstance⟩
  have hp : imagePoint K i = p := PrimeSpectrum.ext (imagePoint_asIdeal K i)
  have hn : ¬ IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
    actualAffineE0Local_not_regular_direct K a r ua ub
      (EPI.Roster.model.left_E0 (EPI.Roster.embed K) i)
      (EPI.Roster.model.quotient_E0 (EPI.Roster.embed K) i)
  exact Eq.mpr (congrArg
    (fun q : PrimeSpectrum (AffineImageRing K) =>
      ¬ IsRegularLocalRing (Localization.AtPrime q.asIdeal)) hp) hn

theorem ten_distinct_nonregular :
    Function.Injective (imagePoint K) ∧
      ∀ i : ActualE0PairIndex,
        ¬ IsRegularLocalRing (Localization.AtPrime (imagePoint K i).asIdeal) :=
  ⟨ten_distinct K, imagePoint_nonregular K⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
