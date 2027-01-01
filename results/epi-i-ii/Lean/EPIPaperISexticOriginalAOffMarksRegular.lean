import EPIPaperISexticOriginalAOffMarksNormal
import EPIPaperISexticActualAffineImageLocalDimension
import EPIPaperISexticOriginalY0MarkedStalkTransport
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! Regularity of the actual A-chart stalks outside the ten marked points,
through the Noetherian local domain of dimension at most one. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace EPIPaperISexticProj
open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalAAffineLocal_regular_offMarks
    (p : PrimeSpectrum (AffineImageRing K)) (hp : p ∉ Set.range (imagePoint K)) :
    IsRegularLocalRing (Localization.AtPrime p.asIdeal) := by
  let R := AffineImageRing K
  let L := Localization.AtPrime p.asIdeal
  let _ : IsDomain R := inferInstanceAs (IsDomain (AffineImageRing K))
  let _ : IsDomain L := IsLocalization.isDomain_of_local_atPrime p.isPrime
  let _ : IsNoetherianRing R := Ideal.Quotient.isNoetherianRing (affineImageIdeal K)
  let _ : IsNoetherianRing L := IsLocalization.isNoetherianRing p.asIdeal.primeCompl L inferInstance
  let _ : Ring.KrullDimLE 1 L := actualAffineImage_local_dimension_le_one K p.asIdeal
  have h : IsIntegrallyClosed L ∧
      ∀ P : Ideal L, P ≠ ⊥ → P.IsPrime → P = IsLocalRing.maximalIdeal L :=
    ⟨originalAAffineLocal_isIntegrallyClosed_offMarks K p hp, fun _ hne hprime =>
      IsLocalRing.eq_maximalIdeal (hprime.isMaximal_of_ne_bot hne)⟩
  let _ : IsPrincipalIdealRing L :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain L).out 4 1).mp h
  exact inferInstanceAs (IsRegularLocalRing L)

/-- This is the very same original qY₀ open immersion, not merely a local
ring on a substitute affine model. -/
theorem originalY0Stalk_regular_offMarks
    (p : PrimeSpectrum (AffineImageRing K)) (hp : p ∉ Set.range (imagePoint K)) :
    IsRegularLocalRing ((LiteralSexticQuotientProj K).presheaf.stalk
      (originalY0SpecInclusion K (p : Spec (CommRingCat.of (AffineImageRing K))))) := by
  let x : Spec (CommRingCat.of (AffineImageRing K)) := p
  let e := (asIso ((originalY0SpecInclusion K).stalkMap x)).commRingCatIsoToRingEquiv
  let s := (StructureSheaf.stalkIso (AffineImageRing K) p).toRingEquiv
  let _ : IsRegularLocalRing (Localization.AtPrime p.asIdeal) :=
    originalAAffineLocal_regular_offMarks K p hp
  exact IsRegularLocalRing.of_ringEquiv (e.trans s.symm).symm

end EPIPaperISexticProj
