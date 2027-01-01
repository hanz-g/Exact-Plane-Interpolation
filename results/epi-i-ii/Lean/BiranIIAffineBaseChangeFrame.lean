import TauCeti.RingTheory.Ideal.AffineBlowup.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-! The actual four coefficient rings in a localized affine Rees chart,
with their specified coefficient maps and the required regularity. -/
namespace BiranII
noncomputable section
universe u
variable {A : Type u} [CommRing A]

abbrev affineChartRing (I : Ideal A) (a : A) :=
  ↥(I.affineBlowup a (Localization.Away a))

def affineChartChangeSource (I : Ideal A) (a s : A) : Type u :=
  Localization.Away (algebraMap A (affineChartRing I a) s)

instance affineChartChangeSourceCommRing (I : Ideal A) (a s : A) :
    CommRing (affineChartChangeSource I a s) :=
  inferInstanceAs (CommRing (Localization.Away (algebraMap A (affineChartRing I a) s)))

instance affineChartChangeSourceChartAlgebra (I : Ideal A) (a s : A) :
    Algebra (affineChartRing I a) (affineChartChangeSource I a s) :=
  inferInstanceAs (Algebra (affineChartRing I a)
    (Localization.Away (algebraMap A (affineChartRing I a) s)))

instance affineChartChangeSourceIsLocalization (I : Ideal A) (a s : A) :
    IsLocalization.Away (algebraMap A (affineChartRing I a) s) (affineChartChangeSource I a s) :=
  inferInstanceAs (IsLocalization.Away (algebraMap A (affineChartRing I a) s)
    (Localization.Away (algebraMap A (affineChartRing I a) s)))

abbrev affineChartChangeIdeal (I : Ideal A) (s : A) :=
  I.map (algebraMap A (Localization.Away s))

abbrev affineChartChangeTarget (I : Ideal A) (a s : A) :=
  affineChartRing (affineChartChangeIdeal I s) (algebraMap A (Localization.Away s) a)

def affineChartChangeSourceCoeff (I : Ideal A) (a s : A) :
    A →+* affineChartChangeSource I a s :=
  (algebraMap (affineChartRing I a) (affineChartChangeSource I a s)).comp
    (algebraMap A (affineChartRing I a))

def affineChartChangeTargetCoeff (I : Ideal A) (a s : A) :
    A →+* affineChartChangeTarget I a s :=
  (algebraMap (Localization.Away s) (affineChartChangeTarget I a s)).comp
    (algebraMap A (Localization.Away s))

instance affineChartChangeSourceAlgebra (I : Ideal A) (a s : A) :
    Algebra A (affineChartChangeSource I a s) :=
  (affineChartChangeSourceCoeff I a s).toAlgebra

instance affineChartChangeTargetAlgebra (I : Ideal A) (a s : A) :
    Algebra A (affineChartChangeTarget I a s) :=
  (affineChartChangeTargetCoeff I a s).toAlgebra

instance affineChartChangeSourceTower (I : Ideal A) (a s : A) :
    IsScalarTower A (affineChartRing I a) (affineChartChangeSource I a s) :=
  IsScalarTower.of_algebraMap_eq' (R := A) (S := affineChartRing I a)
    (A := affineChartChangeSource I a s) rfl

instance affineChartChangeTargetTower (I : Ideal A) (a s : A) :
    IsScalarTower A (Localization.Away s) (affineChartChangeTarget I a s) :=
  IsScalarTower.of_algebraMap_eq' rfl

private theorem canonical_away_lift_apply {R B : Type u} [CommRing R] [CommRing B]
    (s x : R) (g : R →+* B) (h : IsUnit (g s)) :
    IsLocalization.Away.lift (S := Localization.Away s) (g := g) s h
      (algebraMap R (Localization.Away s) x) = g x :=
  IsLocalization.Away.lift_eq (S := Localization.Away s) (g := g) s h x

theorem affineChartChangeSourceCoeff_unit (I : Ideal A) (a s : A) :
    IsUnit (affineChartChangeSourceCoeff I a s s) :=
  IsLocalization.Away.algebraMap_isUnit (S := affineChartChangeSource I a s)
    (algebraMap A (affineChartRing I a) s)

def affineChartChangeSourceBase (I : Ideal A) (a s : A) :
    Localization.Away s →+* affineChartChangeSource I a s :=
  IsLocalization.Away.lift (g := affineChartChangeSourceCoeff I a s) s
    (affineChartChangeSourceCoeff_unit I a s)

set_option maxHeartbeats 800000 in
theorem affineChartChangeSourceBase_apply (I : Ideal A) (a s x : A) :
    affineChartChangeSourceBase I a s (algebraMap A (Localization.Away s) x) =
      affineChartChangeSourceCoeff I a s x :=
  canonical_away_lift_apply s x (affineChartChangeSourceCoeff I a s)
    (affineChartChangeSourceCoeff_unit I a s)

instance affineChartChangeSourceBaseAlgebra (I : Ideal A) (a s : A) :
    Algebra (Localization.Away s) (affineChartChangeSource I a s) :=
  (affineChartChangeSourceBase I a s).toAlgebra

instance affineChartChangeSourceBaseTower (I : Ideal A) (a s : A) :
    IsScalarTower A (Localization.Away s) (affineChartChangeSource I a s) :=
  IsScalarTower.of_algebraMap_eq (R := A) (S := Localization.Away s)
    (A := affineChartChangeSource I a s) (fun x =>
      (affineChartChangeSourceBase_apply I a s x).symm)

section Domain
variable [IsDomain A]

theorem affineChartChange_away_coeff_injective (s : A) (hs : s ≠ 0) :
    Function.Injective (algebraMap A (Localization.Away s)) :=
  IsLocalization.injective (Localization.Away s) (powers_le_nonZeroDivisors_of_noZeroDivisors hs)

theorem affineChartChange_chart_isDomain (I : Ideal A) (a : A) (ha : a ≠ 0) :
    IsDomain (affineChartRing I a) := by
  let S := Localization.Away a
  let := IsLocalization.Away.isDomain (S := S) ha
  exact Function.Injective.isDomain (I.affineBlowup a S).val.toRingHom Subtype.val_injective

theorem affineChartChange_chart_coeff_injective (I : Ideal A) (a : A) (ha : a ≠ 0) :
    Function.Injective (algebraMap A (affineChartRing I a)) :=
  Ideal.algebraMap_affineBlowup_injective (I := I) (S := Localization.Away a)
    (IsRegular.of_ne_zero ha).left

theorem affineChartChange_source_domain (I : Ideal A) (a s : A) (ha : a ≠ 0) (hs : s ≠ 0) :
    IsDomain (affineChartChangeSource I a s) := by
  let := affineChartChange_chart_isDomain I a ha
  have hcs : algebraMap A (affineChartRing I a) s ≠ 0 :=
    fun h => hs (affineChartChange_chart_coeff_injective I a ha (h.trans (map_zero _).symm))
  exact IsLocalization.Away.isDomain (S := affineChartChangeSource I a s) hcs

theorem affineChartChange_target_domain (I : Ideal A) (a s : A) (ha : a ≠ 0) (hs : s ≠ 0) :
    IsDomain (affineChartChangeTarget I a s) := by
  let := IsLocalization.Away.isDomain (S := Localization.Away s) hs
  have hba : algebraMap A (Localization.Away s) a ≠ 0 := by
    intro h
    exact ha (affineChartChange_away_coeff_injective s hs (h.trans (map_zero _).symm))
  exact affineChartChange_chart_isDomain (affineChartChangeIdeal I s) _ hba

theorem affineChartChange_source_coeff_injective (I : Ideal A) (a s : A) (ha : a ≠ 0) (hs : s ≠ 0) :
    Function.Injective (affineChartChangeSourceCoeff I a s) := by
  let := affineChartChange_chart_isDomain I a ha
  have hcs : algebraMap A (affineChartRing I a) s ≠ 0 := by
    intro h
    exact hs (affineChartChange_chart_coeff_injective I a ha (h.trans (map_zero _).symm))
  exact (affineChartChange_away_coeff_injective _ hcs).comp
    (affineChartChange_chart_coeff_injective I a ha)

theorem affineChartChange_target_coeff_injective (I : Ideal A) (a s : A) (ha : a ≠ 0) (hs : s ≠ 0) :
    Function.Injective (affineChartChangeTargetCoeff I a s) := by
  let := IsLocalization.Away.isDomain (S := Localization.Away s) hs
  have hba : algebraMap A (Localization.Away s) a ≠ 0 := by
    intro h
    exact ha (affineChartChange_away_coeff_injective s hs (h.trans (map_zero _).symm))
  exact (affineChartChange_chart_coeff_injective (affineChartChangeIdeal I s) _ hba).comp
    (affineChartChange_away_coeff_injective s hs)

end Domain
end
end BiranII
