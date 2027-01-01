import EPIPaperISexticOriginalCobleDVRSecondGlobalReesIntegral
import EPIPaperISexticOriginalCobleDVRSecondEveryOpenTauRegular
import EPIActualPrincipalGenericFibre

/-! The customary generic fibre over the original DVR is the literal
D(τ) in the same original second total scheme, with its true projection.
The generic open is nonempty by actual regularity and integrality. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev r := originalCobleDVRSecondGlobalParameter K v

abbrev originalCobleDVRSecondGenericOpen : (X K v).Opens :=
  (X K v).basicOpen (r K v)

omit [CharZero K] [IsAlgClosed K] in
abbrev originalCobleDVRFractionArrow :
    Spec (CommRingCat.of (FractionRing (PowerSeries K))) ⟶ Spec (CommRingCat.of (PowerSeries K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (FractionRing (PowerSeries K))))

private theorem exists_originalCobleDVRSecondGenericCoefficient :
    ∃ q : (originalCobleDVRSecondGenericOpen K v).toScheme ⟶
        Spec (CommRingCat.of (FractionRing (PowerSeries K))),
      IsPullback q (originalCobleDVRSecondGenericOpen K v).ι
        (originalCobleDVRFractionArrow K) (originalCobleDVRSecondCoefficientProjection K v) := by
  let _ : IsLocalization.Away (PowerSeries.X : PowerSeries K) (FractionRing (PowerSeries K)) :=
    EPI.ActualPrincipalGenericFibre.powerSeries_fractionRing_isAway_X K
  exact EPI.ActualPrincipalGenericFibre.basicOpen_isPullback_SpecMap_isAway
    (S := FractionRing (PowerSeries K)) (originalCobleDVRSecondCoefficientProjection K v) PowerSeries.X

def originalCobleDVRSecondGenericCoefficient :
    (originalCobleDVRSecondGenericOpen K v).toScheme ⟶
      Spec (CommRingCat.of (FractionRing (PowerSeries K))) :=
  Classical.choose (exists_originalCobleDVRSecondGenericCoefficient K v)

theorem originalCobleDVRSecond_generic_fibre_cartesian :
    IsPullback (originalCobleDVRSecondGenericCoefficient K v)
      (originalCobleDVRSecondGenericOpen K v).ι (originalCobleDVRFractionArrow K)
      (originalCobleDVRSecondCoefficientProjection K v) :=
  Classical.choose_spec (exists_originalCobleDVRSecondGenericCoefficient K v)

theorem originalCobleDVRSecond_generic_open_nonempty :
    ((originalCobleDVRSecondGenericOpen K v : (X K v).Opens) : Set (X K v)).Nonempty := by
  let _ : IsIntegral (X K v) := originalCobleDVRSecondGlobalRees_isIntegral K v
  have hR := originalCobleDVRSecond_everyOpen_tau_regular K v ⊤
  have hn : r K v ≠ 0 := by
    intro h
    let f := (X K v).presheaf.map (⊤ : (X K v).Opens).leTop.op
    have hf : (X K v).presheaf.map (⊤ : (X K v).Opens).leTop.op (r K v) = 0 :=
      (congrArg f.hom h).trans f.hom.map_zero
    exact (one_ne_zero : (1 : Γ(X K v,⊤)) ≠ 0)
      (hR.left (by simp only [hf,zero_mul]))
  exact (Opens.ne_bot_iff_nonempty (originalCobleDVRSecondGenericOpen K v)).mp
    (fun h => hn ((basicOpen_eq_bot_iff (r K v)).mp h))

end EPIPaperISexticProj.E0AlgebraicSpecialization
