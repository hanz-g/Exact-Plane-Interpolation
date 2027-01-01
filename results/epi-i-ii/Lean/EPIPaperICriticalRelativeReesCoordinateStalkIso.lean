import EPIPaperICriticalRelativeReesCutToModel
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Both inverse composites on the same actual Rees chart. Localize at the
prime induced by the comparison itself, and then read back the original
Proj stalk at the image of that precise chart point. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalRelativeReesCoordinateStalkIso
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalRelativeReesModelToCut EPIPaperI.CriticalRelativeReesCutToModel
open MvPolynomial

noncomputable section
variable {k : Type*} [Field k]

/-- Nonzeroness can be checked by the already validated actual map to the
model, without a proof of injectivity or yet asserting an inverse. -/
private theorem model_denominator_ne (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) : modelBase p i a (denominator p i a) ≠ 0 := by
  let : IsDomain (Model p i a) := Localization.Away.isDomain (modelSeparator_ne p hp i a)
  rw [modelDenominator]
  exact mul_ne_zero (modelBase_sep_unit p i a).ne_zero (modelU_ne p hp i a)

private theorem actualChart_isDomain (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) : IsDomain (Chart p i a) := by
  have hn : denominator p i a ≠ 0 := fun h =>
    model_denominator_ne p hp i a ((congrArg (modelBase p i a) h).trans (map_zero (modelBase p i a)))
  let : IsDomain (SourceDenomAway p i a) := Localization.Away.isDomain hn
  let valMap : FractionChart p i a →+* SourceDenomAway p i a :=
    ((center p).affineBlowup (denominator p i a) (SourceDenomAway p i a)).val.toRingHom
  let : IsDomain (FractionChart p i a) := Function.Injective.isDomain valMap Subtype.val_injective
  let e : Chart p i a ≃+* FractionChart p i a := nativeToFractionChart p i a
  exact Function.Injective.isDomain e.toRingHom e.injective

/-- Elaborate the localization instance once in a generic ring, before
specializing to the reducible actual degree-zero Rees chart. -/
private theorem domainOfAway {A : Type*} [CommRing A] [IsDomain A] {s : A}
    (hs : s ≠ 0) : IsDomain (Localization.Away s) :=
  IsLocalization.Away.isDomain (R := A) (S := Localization.Away s) hs

private theorem actualChart_separator_ne (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) :
    coeff p i a (separator p i) ≠ 0 := by
  intro hz
  have hC : cutCoeff p i a (separator p i) = 0 :=
    (congrArg (cutMap p i a) hz).trans (map_zero (cutMap p i a))
  have hM : modelBase p i a (separator p i) = 0 :=
    (cutToModel_base p hp i a (separator p i)).symm.trans
      ((congrArg (cutToModel p hp i a) hC).trans (map_zero (cutToModel p hp i a)))
  let : IsDomain (Model p i a) := domainOfAway (modelSeparator_ne p hp i a)
  exact (modelBase_sep_unit p i a).ne_zero hM

private theorem actualCut_isDomain (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) : IsDomain (Cut p i a) :=
  @domainOfAway (Chart p i a) inferInstance (actualChart_isDomain p hp i a)
    (coeff p i a (separator p i)) (actualChart_separator_ne p hp i a)

private theorem cutDenominator_leftRegular (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (i : Fin 10) (a : Fin 2) :
    IsLeftRegular (cutCoeff p i a (denominator p i a)) := by
  let : IsDomain (Cut p i a) := actualCut_isDomain p hp i a
  have hn : cutCoeff p i a (denominator p i a) ≠ 0 := fun hz =>
    model_denominator_ne p hp i a ((cutToModel_base p hp i a (denominator p i a)).symm.trans
      ((congrArg (cutToModel p hp i a) hz).trans (map_zero (cutToModel p hp i a))))
  exact fun _ _ h => mul_left_cancel₀ hn h

private theorem chartToActualCut_unique (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) (f g : Chart p i a →+* Cut p i a)
    (hf : f.comp (coeff p i a) = cutCoeff p i a)
    (hg : g.comp (coeff p i a) = cutCoeff p i a) : f = g := by
  let : Algebra (Plane k) (Cut p i a) := (cutCoeff p i a).toAlgebra
  let e := nativeToFractionChart p i a
  have hs (z : Plane k) : e.symm (algebraMap (Plane k) (FractionChart p i a) z) =
      coeff p i a z :=
    e.injective ((e.apply_symm_apply _).trans (nativeToFractionChart_coeff p i a z).symm)
  let extend (b : Chart p i a →+* Cut p i a)
      (hb : b.comp (coeff p i a) = cutCoeff p i a) :
      FractionChart p i a →ₐ[Plane k] Cut p i a :=
    { __ := b.comp e.symm.toRingHom
      commutes' := fun r => by
        change b (e.symm (algebraMap (Plane k) (FractionChart p i a) r)) = cutCoeff p i a r
        rw [hs]
        exact RingHom.congr_fun hb r }
  have hreg : IsLeftRegular (algebraMap (Plane k) (Cut p i a) (denominator p i a)) :=
    cutDenominator_leftRegular p hp i a
  have he : extend f hf = extend g hg :=
    Ideal.affineBlowup_algHom_ext (A := Plane k) (B := Cut p i a)
      (I := center p) (a := denominator p i a) (S := SourceDenomAway p i a) hreg
  apply RingHom.ext
  intro z
  have hh := congrArg (fun b : FractionChart p i a →ₐ[Plane k] Cut p i a => b (e z)) he
  change f (e.symm (e z)) = g (e.symm (e z)) at hh
  simpa only [RingEquiv.symm_apply_apply] using hh

theorem modelToCut_cutToModel (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) :
    (modelToCut p i a).comp (cutToModel p hp i a) = RingHom.id (Cut p i a) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (coeff p i a (separator p i)))
  change ((modelToCut p i a).comp (cutToModel p hp i a)).comp (cutMap p i a) =
    (RingHom.id (Cut p i a)).comp (cutMap p i a)
  apply chartToActualCut_unique p hp i a
  · apply RingHom.ext
    intro f
    change modelToCut p i a (cutToModel p hp i a (cutCoeff p i a f)) = cutCoeff p i a f
    rw [cutToModel_base]
    exact RingHom.congr_fun (modelToCut_base p i a) f
  · rfl

theorem cutToModel_modelToCut (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) :
    (cutToModel p hp i a).comp (modelToCut p i a) = RingHom.id (Model p i a) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (modelSeparator p i a))
  change ((cutToModel p hp i a).comp (modelToCut p i a)).comp (modelInclusion p i a) =
    (RingHom.id (Model p i a)).comp (modelInclusion p i a)
  apply MvPolynomial.ringHom_ext
  · intro r
    change cutToModel p hp i a (modelToCut p i a (modelInclusion p i a (C r))) =
      modelInclusion p i a (C r)
    rw [(modelToCut_coordinates p i a).2.2]
    change cutToModel p hp i a (cutCoeff p i a (C r)) = _
    exact (cutToModel_base p hp i a (C r)).trans
      (congrArg (modelInclusion p i a) (modelBasePoly_C p i a r))
  · intro d
    fin_cases d
    · change cutToModel p hp i a (modelToCut p i a (modelInclusion p i a (X 0))) =
        modelInclusion p i a (X 0)
      rw [(modelToCut_coordinates p i a).1, cutToModel_base, modelBase_axis_image, ite_eq_left rfl]
    · change cutToModel p hp i a (modelToCut p i a (modelInclusion p i a (X 1))) =
        modelInclusion p i a (X 1)
      rw [(modelToCut_coordinates p i a).2.1, cutToModel_ratio]

def trueCoordinateModel (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) : Cut p i a ≃+* Model p i a where
  __ := cutToModel p hp i a
  invFun := modelToCut p i a
  left_inv z := RingHom.congr_fun (modelToCut_cutToModel p hp i a) z
  right_inv z := RingHom.congr_fun (cutToModel_modelToCut p hp i a) z

def pointOnActualCut (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) (y : PrimeSpectrum (Model p i a)) :
    PrimeSpectrum (Cut p i a) :=
  PrimeSpectrum.comap (trueCoordinateModel p hp i a).toRingHom y

def trueLocalCoordinateRing (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) (y : PrimeSpectrum (Model p i a)) :
    Localization.AtPrime (pointOnActualCut p hp i a y).asIdeal ≃+* Localization.AtPrime y.asIdeal :=
  Localization.localRingEquiv (pointOnActualCut p hp i a y).asIdeal y.asIdeal
    (trueCoordinateModel p hp i a) rfl

theorem trueLocalCoordinateRing_readback
    (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) (y : PrimeSpectrum (Model p i a)) (z : Cut p i a) :
    trueLocalCoordinateRing p hp i a y (algebraMap (Cut p i a) _ z) =
      algebraMap (Model p i a) _ (cutToModel p hp i a z) :=
  Localization.localRingHom_to_map (pointOnActualCut p hp i a y).asIdeal y.asIdeal
    (trueCoordinateModel p hp i a).toRingHom rfl z

/-- The comparison at these exact two localizations is fixed by its
readback on the original cut coefficients. -/
theorem trueLocalCoordinateRing_unique
    (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) (y : PrimeSpectrum (Model p i a))
    (f : Localization.AtPrime (pointOnActualCut p hp i a y).asIdeal →+*
      Localization.AtPrime y.asIdeal)
    (h : ∀ z : Cut p i a, f (algebraMap (Cut p i a) _ z) =
      algebraMap (Model p i a) _ (cutToModel p hp i a z)) :
    f = (trueLocalCoordinateRing p hp i a y).toRingHom :=
  (Localization.localRingHom_unique (pointOnActualCut p hp i a y).asIdeal y.asIdeal
    (trueCoordinateModel p hp i a).toRingHom rfl h).symm

/-- The true scheme stalk at the actual Rees chart point, not an abstract
regular local ring with the same dimension. -/
def trueReesStalkModel
    (p : Marks k) (hp : Function.Injective (centralMarks p))
    (i : Fin 10) (a : Fin 2) (y : PrimeSpectrum (Model p i a)) :
    (Proj (reesAlgebra.grade (center p))).presheaf.stalk
      (cutInclusion p i a (pointOnActualCut p hp i a y)) ≅
        CommRingCat.of (Localization.AtPrime y.asIdeal) :=
  cutStalkIso p i a (pointOnActualCut p hp i a y) ≪≫
    (trueLocalCoordinateRing p hp i a y).toCommRingCatIso

end
end EPIPaperI.CriticalRelativeReesCoordinateStalkIso
