import EPIPaperISexticOriginalCobleOldArmComplement
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Topology.NoetherianSpace
import Mathlib.RingTheory.Polynomial.Basic

/-! A Noetherian topology on the actual plane and its exact punctured
original sextic. The proof forgets homogeneity of the prime ideal;
it does not replace any scheme or assume quasi-compactness in the endpoint. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open scoped AlgebraicGeometry
open EPIPaperI.ActualPlaneChartZero.NativeScheme (originalPlane)
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

private def oldPlaneUnderlyingPrime (x : ProjectiveSpectrum (planeGrade K)) :
    PrimeSpectrum (SexticPlanePoly K) :=
  ⟨x.asHomogeneousIdeal.toIdeal, x.isPrime⟩

private theorem oldPlaneUnderlyingPrime_preimage (T : Set (SexticPlanePoly K)) :
    oldPlaneUnderlyingPrime K ⁻¹' PrimeSpectrum.zeroLocus T =
      ProjectiveSpectrum.zeroLocus (planeGrade K) T := rfl

private theorem oldPlaneUnderlyingPrime_isInducing :
    IsInducing (oldPlaneUnderlyingPrime K) where
  eq_induced := by
    simp only [TopologicalSpace.ext_iff, ← isClosed_compl_iff,
      ProjectiveSpectrum.isClosed_iff_zeroLocus, isClosed_induced_iff,
      PrimeSpectrum.isClosed_iff_zeroLocus]
    intro s
    constructor
    · rintro ⟨T, hT⟩
      exact ⟨PrimeSpectrum.zeroLocus T, ⟨T, rfl⟩,
        (oldPlaneUnderlyingPrime_preimage K T).trans hT.symm⟩
    · rintro ⟨_, ⟨T, rfl⟩, hT⟩
      exact ⟨T, hT.symm.trans (oldPlaneUnderlyingPrime_preimage K T)⟩

theorem originalCobleOldPlane_noetherianSpace : TopologicalSpace.NoetherianSpace (originalPlane K) := by
  change TopologicalSpace.NoetherianSpace (ProjectiveSpectrum (planeGrade K))
  let _ : IsNoetherianRing (SexticPlanePoly K) :=
    inferInstanceAs (IsNoetherianRing (MvPolynomial (Fin 3) K))
  exact (oldPlaneUnderlyingPrime_isInducing K).noetherianSpace

variable [CharZero K] [IsAlgClosed K]

local notation "π₀" => originalCobleGluedOldProjection K
local notation "U₀" => originalCobleMarkedPlaneComplement K

/-- This is the true morphism from the full inverse image of U₀, not a
new map with the same underlying range. -/
theorem originalCobleOldPuncturedLeg_comp_isOpenImmersion :
    IsOpenImmersion ((π₀ ⁻¹ᵁ U₀).ι ≫ π₀) := by
  let f := morphismRestrict π₀ U₀
  let _ : IsIso f := originalCobleGluedOldProjection_restrict_isIso K
  have h := (isPullback_morphismRestrict π₀ U₀).w
  have hOpen : IsOpenImmersion (f ≫ (U₀).ι) := inferInstance
  exact (congrArg (fun g => IsOpenImmersion g) h).mp hOpen

/-- The domain of the literal pullback has Noetherian topology, so
the inclusion into the full old arm is quasi-compact. -/
theorem originalCobleOldPuncturedSextic_noetherianSpace :
    TopologicalSpace.NoetherianSpace (↥(pullback ((π₀ ⁻¹ᵁ U₀).ι ≫ π₀)
      (literalSexticOriginalQuotientToPlane K) : Scheme.{u})) := by
  let r := (π₀ ⁻¹ᵁ U₀).ι ≫ π₀
  let q := literalSexticOriginalQuotientToPlane K
  let a := pullback.snd r q
  let _ : IsClosedImmersion q := literalSexticOriginalQuotientToPlane_isClosedImmersion K
  let _ : IsOpenImmersion r := originalCobleOldPuncturedLeg_comp_isOpenImmersion K
  let _ : IsOpenImmersion a := MorphismProperty.pullback_snd r q ‹IsOpenImmersion r›
  let _ : TopologicalSpace.NoetherianSpace (originalPlane K) := originalCobleOldPlane_noetherianSpace K
  have h := q.isClosedEmbedding.isEmbedding.isInducing.comp a.isOpenEmbedding.isEmbedding.isInducing
  exact h.noetherianSpace

end EPIPaperISexticProj.E0AlgebraicSpecialization
