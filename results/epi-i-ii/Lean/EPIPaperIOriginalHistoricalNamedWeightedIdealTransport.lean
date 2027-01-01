import EPIPaperIOriginalCanonicalMarkedFibreH0

/-! Precisely what must still be checked for an independently named old J on
an old projection. The weak residual comparison is of the actual pulled
base ideals; a stronger base equality is sufficient, but support equality
is not. No identification of an independently constructed old scheme is
assumed except the explicit over-plane equation for its comparison. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperI.OriginalHistoricalNamedWeightedIdealTransport

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.OriginalCanonicalMarkedFibreH0

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

open EPIPaperI.OriginalNamedWeightedIdealHandoff

theorem historical_named_ideal_transport_iff_same_pulled_marked_base
    {K : Type u} [Field K] {Yold Y : Scheme.{u}}
    (πold : Yold ⟶ originalPlane K) (π : Y ⟶ originalPlane K) (c : Yold ≅ Y)
    (hπ : c.hom ≫ π = πold)
    (a b : Fin 10 → K) (n : Fin 10 → ℕ)
    (hDistinct : Function.Injective (fun i => (a i, b i)))
    (Jold : Yold.IdealSheafData) (Bold : (originalPlane K).IdealSheafData)
    (hOld : Jold = Bold.comap πold) :
    Jold = (fibreWeightedIdeal π a b n).comap c.hom ↔
      Bold.comap πold = (⨅ i, (originalPointX₀ (a i) (b i)).ker ^ n i).comap πold := by
  let m (i : Fin 10) := originalPointX₀ (a i) (b i)
  let I : (originalPlane K).IdealSheafData := ⨅ i, (m i).ker ^ n i
  have hCanon : fibreWeightedIdeal π a b n = I.comap π :=
    original_named_weighted_ideal_eq_base_intersection_pullback π a b n hDistinct
      (fun i => pullback π (m i)) (fun i => pullback.fst π (m i))
      (fun i => pullback.snd π (m i)) (fun i => IsPullback.of_hasPullback π (m i)) _ rfl
  have hCompare : (fibreWeightedIdeal π a b n).comap c.hom = I.comap πold :=
    (congrArg (fun T : Y.IdealSheafData => T.comap c.hom) hCanon).trans
      ((Scheme.IdealSheafData.comap_comp I c.hom π).symm.trans
        (congrArg (fun f : Yold ⟶ originalPlane K => I.comap f) hπ))
  change Jold = (fibreWeightedIdeal π a b n).comap c.hom ↔
    Bold.comap πold = I.comap πold
  constructor
  · exact fun h => hOld.symm.trans (h.trans hCompare)
  · exact fun h => hOld.trans (h.trans hCompare.symm)

end EPIPaperI.OriginalHistoricalNamedWeightedIdealTransport
