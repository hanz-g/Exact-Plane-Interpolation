import EPIPaperICriticalActualRelativeReesDirectionPoint
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! Identify the maximal ideal at the precise original marked Rees slope
in the chart model. The base variable still lies in PowerSeries k; it is
not a third polynomial variable in this ring. -/
namespace EPIPaperI.CriticalActualRelativeReesDirectionIdeal
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalRelativeReesModelToCut EPIPaperI.CriticalActualRelativeReesDirectionPoint
open MvPolynomial

noncomputable section
variable {k : Type*} [Field k]

/-- Generator order t, the centered ratio W−direction, the axis U. -/
def directionGenerator (direction : Base k) : Fin 3 → Plane k :=
  Fin.cases (C PowerSeries.X)
    (Fin.cases (X 1 - C direction) (fun _ => X 0))

def directionIdeal (direction : Base k) : Ideal (Plane k) :=
  Ideal.span (Set.range (directionGenerator direction))

private theorem directionGenerator_mem (direction : Base k) (j : Fin 3) :
    directionGenerator direction j ∈ directionIdeal direction :=
  Ideal.subset_span ⟨j, rfl⟩

private theorem value_C (direction x : Base k) :
    directionPolyValue direction (C x) = residue k x := eval₂Hom_C _ _ x

private theorem value_U (direction : Base k) : directionPolyValue direction (X 0) = 0 :=
  (eval₂Hom_X' _ _ (0 : Fin 2)).trans (ite_eq_left rfl)

private theorem value_W (direction : Base k) : directionPolyValue direction (X 1) = residue k direction :=
  (eval₂Hom_X' _ _ (1 : Fin 2)).trans (ite_eq_right (by decide : (1 : Fin 2) ≠ 0))

private theorem quotient_scalar (direction x : Base k) :
    Ideal.Quotient.mk (directionIdeal direction) (C (PowerSeries.C (residue k x))) =
      Ideal.Quotient.mk (directionIdeal direction) (C x) := by
  have ht : (C (PowerSeries.X : Base k) : Plane k) ∈ directionIdeal direction :=
    directionGenerator_mem direction 0
  have hz : residue k (x - PowerSeries.C (residue k x)) = 0 := by
    rw [map_sub, PowerSeries.constantCoeff_C, sub_self]
  obtain ⟨w, hw⟩ := PowerSeries.X_dvd_iff.mpr hz
  have hmem : C (x - PowerSeries.C (residue k x)) ∈ directionIdeal direction := by
    rw [hw, map_mul]
    exact (directionIdeal direction).mul_mem_right (C w) ht
  symm
  apply sub_eq_zero.mp
  rw [← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact hmem

private def scalarSection (k : Type*) [Field k] : k →+* Plane k :=
  (C : Base k →+* Plane k).comp PowerSeries.C

private theorem quotient_factor (direction : Base k) :
    ((Ideal.Quotient.mk (directionIdeal direction)).comp (scalarSection k)).comp
        (directionPolyValue direction) = Ideal.Quotient.mk (directionIdeal direction) := by
  let q : Plane k →+* (Plane k ⧸ directionIdeal direction) := Ideal.Quotient.mk _
  apply MvPolynomial.ringHom_ext
  · intro x
    change q (scalarSection k (directionPolyValue direction (C x))) = q (C x)
    rw [value_C]
    exact quotient_scalar direction x
  · intro j
    fin_cases j
    · change q (scalarSection k (directionPolyValue direction (X 0))) = q (X 0)
      have hm : (X 0 : Plane k) ∈ directionIdeal direction := directionGenerator_mem direction 2
      rw [value_U, map_zero (scalarSection k), map_zero q]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr hm).symm
    · change q (scalarSection k (directionPolyValue direction (X 1))) = q (X 1)
      have hm : (X 1 - C direction : Plane k) ∈ directionIdeal direction :=
        directionGenerator_mem direction 1
      have hW : q (X 1) = q (C direction) := by
        apply sub_eq_zero.mp
        rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact hm
      rw [value_W]
      exact (quotient_scalar direction direction).trans hW.symm

/-- The genuine centered slope evaluation has exactly the three generator
kernel, rather than merely vanishing on those generators. -/
theorem directionIdeal_eq_ker (direction : Base k) :
    directionIdeal direction = RingHom.ker (directionPolyValue direction) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change directionGenerator direction j ∈ RingHom.ker (directionPolyValue direction)
    apply RingHom.mem_ker.mpr
    fin_cases j
    · change directionPolyValue direction (C PowerSeries.X) = 0
      exact (value_C direction PowerSeries.X).trans PowerSeries.constantCoeff_X
    · change directionPolyValue direction (X 1 - C direction) = 0
      rw [map_sub, value_W, value_C, sub_self]
    · change directionPolyValue direction (X 0) = 0
      exact value_U direction
  · intro z hz
    have h := RingHom.congr_fun (quotient_factor direction) z
    change Ideal.Quotient.mk (directionIdeal direction)
      (scalarSection k (directionPolyValue direction z)) =
        Ideal.Quotient.mk (directionIdeal direction) z at h
    rw [RingHom.mem_ker] at hz
    rw [hz, map_zero, map_zero] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h.symm

/-- The same polynomial coordinate ideal extends to the actual evaluated
separator cut in the model. No axis or uniformizer has been inverted. -/
def directionModelPrime (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) (direction : Base k) : PrimeSpectrum (Model p i a) :=
  PrimeSpectrum.comap (directionModelValue p hp i a direction) (⊥ : PrimeSpectrum k)

private theorem direction_model_read (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) (direction : Base k) (f : Plane k) :
    directionModelValue p hp i a direction (modelInclusion p i a f) =
      directionPolyValue direction f :=
  IsLocalization.Away.lift_eq (modelSeparator p i a) _ f

theorem directionModelPrime_asIdeal (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) (direction : Base k) :
    (directionModelPrime p hp i a direction).asIdeal =
      (directionIdeal direction).map (modelInclusion p i a) := by
  let J : Ideal (Model p i a) := (directionModelPrime p hp i a direction).asIdeal
  have hu : J.under (Plane k) = directionIdeal direction := by
    rw [directionIdeal_eq_ker]
    ext f
    change directionModelValue p hp i a direction (modelInclusion p i a f) ∈ (⊥ : Ideal k) ↔
      f ∈ RingHom.ker (directionPolyValue direction)
    rw [Ideal.mem_bot, RingHom.mem_ker, direction_model_read]
  have he := IsLocalization.map_under (Submonoid.powers (modelSeparator p i a)) (Model p i a) J
  change J = (directionIdeal direction).map (algebraMap (Plane k) (Model p i a))
  rw [← hu]
  exact he.symm

theorem original_cut_prime_over_direction_model (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2)
    (direction : Base k) :
    directionCutPoint p hp i a direction =
      PrimeSpectrum.comap (EPIPaperI.CriticalRelativeReesCutToModel.cutToModel p hp i a)
        (directionModelPrime p hp i a direction) :=
  directionCutPoint_comap p hp i a direction

end
end EPIPaperI.CriticalActualRelativeReesDirectionIdeal
