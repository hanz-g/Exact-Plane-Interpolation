import EPIPaperICriticalActualRelativeReesDirectionIdeal
import EPIPaperICriticalRelativeReesCoordinateStalkIso
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! The exact separator-at-prime localization bridge, then the existing
actual Rees scheme stalk. This only transports the already identified
slope-coordinate ideal; it does not change the residue field or center. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalActualRelativeReesDirectionLocalQuotient
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalRelativeReesModelToCut EPIPaperI.CriticalRelativeReesCoordinateStalkIso
open EPIPaperI.CriticalActualRelativeReesDirectionPoint EPIPaperI.CriticalActualRelativeReesDirectionIdeal
open MvPolynomial

noncomputable section
variable {k : Type*} [Field k]

instance directionIdeal_isMaximal (direction : Base k) : (directionIdeal direction).IsMaximal := by
  rw [directionIdeal_eq_ker]
  apply RingHom.ker_isMaximal_of_surjective
  intro r
  refine ⟨C (PowerSeries.C r), ?_⟩
  have hc : directionPolyValue direction (C (PowerSeries.C r)) = residue k (PowerSeries.C r) :=
    eval₂Hom_C _ _ _
  exact hc.trans (PowerSeries.constantCoeff_C r)

private theorem model_value_on_polynomial (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) (direction : Base k) (f : Plane k) :
    directionModelValue p hp i a direction (modelInclusion p i a f) = directionPolyValue direction f :=
  IsLocalization.Away.lift_eq (modelSeparator p i a) _ f

theorem directionModelPrime_comap_modelInclusion (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) (direction : Base k) :
    (directionModelPrime p hp i a direction).asIdeal.comap (modelInclusion p i a) =
      directionIdeal direction := by
  ext f
  change directionModelValue p hp i a direction (modelInclusion p i a f) ∈ (⊥ : Ideal k) ↔
    f ∈ directionIdeal direction
  rw [Ideal.mem_bot, model_value_on_polynomial, directionIdeal_eq_ker, RingHom.mem_ker]

abbrev DirectionModelLocal (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) (direction : Base k) :=
  Localization.AtPrime (directionModelPrime p hp i a direction).asIdeal

/-- Localizing the real separator cut at this prime localizes the original
polynomial ring directly at this very same slope ideal. -/
theorem modelLocal_isLocalization_at_directionIdeal (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) (direction : Base k) :
    IsLocalization.AtPrime (DirectionModelLocal p hp i a direction) (directionIdeal direction) := by
  have h := directionModelPrime_comap_modelInclusion p hp i a direction
  let y : PrimeSpectrum (Model p i a) := directionModelPrime p hp i a direction
  have hm : (directionIdeal direction).primeCompl =
      (y.asIdeal.comap (modelInclusion p i a)).primeCompl := by
    ext f
    change (f ∉ directionIdeal direction) ↔ f ∉ y.asIdeal.comap (modelInclusion p i a)
    change (f ∉ directionIdeal direction) ↔
      f ∉ (directionModelPrime p hp i a direction).asIdeal.comap (modelInclusion p i a)
    rw [h]
  change IsLocalization (directionIdeal direction).primeCompl (DirectionModelLocal p hp i a direction)
  rw [hm]
  exact IsLocalization.isLocalization_atPrime_localization_atPrime
    (M := Submonoid.powers (modelSeparator p i a)) y.asIdeal

def directionQuotientToModelLocal (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) (direction : Base k) (n : ℕ) :
    (Plane k ⧸ directionIdeal direction ^ n) ≃+*
      (DirectionModelLocal p hp i a direction ⧸
        IsLocalRing.maximalIdeal (DirectionModelLocal p hp i a direction) ^ n) := by
  letI := modelLocal_isLocalization_at_directionIdeal p hp i a direction
  exact (IsLocalization.AtPrime.equivQuotMaximalIdealPow (directionIdeal direction)
    (DirectionModelLocal p hp i a direction) n).toRingEquiv

theorem directionQuotientToModelLocal_mk (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) (direction : Base k)
    (n : ℕ) (f : Plane k) :
    directionQuotientToModelLocal p hp i a direction n (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (algebraMap (Plane k) (DirectionModelLocal p hp i a direction) f) := by
  let : IsLocalization.AtPrime (DirectionModelLocal p hp i a direction) (directionIdeal direction) :=
    modelLocal_isLocalization_at_directionIdeal p hp i a direction
  exact IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk (directionIdeal direction)
    (DirectionModelLocal p hp i a direction) n f

/-- The point fed to the strict existing Rees-stalk comparison is exactly
the named direction point, not a later choice of a point in the fibre. -/
theorem direction_point_same_as_actual_comap (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) (direction : Base k) :
    directionCutPoint p hp i a direction =
      pointOnActualCut p hp i a (directionModelPrime p hp i a direction) :=
  original_cut_prime_over_direction_model p hp i a direction

def actualDirectionReesStalk (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) (direction : Base k) :
    (Proj (reesAlgebra.grade (center p))).presheaf.stalk
      (cutInclusion p i a (directionCutPoint p hp i a direction)) ≅
        CommRingCat.of (DirectionModelLocal p hp i a direction) := by
  rw [direction_point_same_as_actual_comap p hp i a direction]
  exact trueReesStalkModel p hp i a (directionModelPrime p hp i a direction)

end
end EPIPaperI.CriticalActualRelativeReesDirectionLocalQuotient
