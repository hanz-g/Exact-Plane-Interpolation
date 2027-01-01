import EPIPaperIFiniteLinkedBound

/-! Upper bounds for the top trace by the difference of two
finite nullities. No finiteness hypothesis on the curve coordinate
ring, or on a separately supplied space of traces, is required. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals

def topTransfer (D : Div) (b : Ten → PowerSeries K × PowerSeries K)
    (x y : coeffRing K) (p a c : ℕ) (hq : 0 < q) :
    topImages D b x y p a c hq →ₗ[K]
      (symbols D b x y q p a c (q*a)).map (topProjection x a hq) :=
  ((embedTrace (fibre K x) (fibre K y) a c).comp
    (topImages D b x y p a c hq).subtype).codRestrict _ (fun z => z.property)

theorem topTransfer_injective (D : Div) (b : Ten → PowerSeries K × PowerSeries K)
    (hx : fibre K x ≠ 0) (cop : IsRelPrime (fibre K x) (fibre K y))
    (p a c : ℕ) (hq : 0 < q) : Function.Injective (topTransfer D b x y p a c hq) :=
  fun _ _ e => Subtype.ext (embed_injective hx cop a c (congrArg Subtype.val e))

theorem top_finite (D : Div) (b : Ten → PowerSeries K × PowerSeries K)
    (hx : fibre K x ≠ 0) (cop : IsRelPrime (fibre K x) (fibre K y))
    (p a c : ℕ) (hq : 0 < q) : FiniteDimensional K (topImages D b x y p a c hq) :=
  FiniteDimensional.of_injective _ (topTransfer_injective D b hx cop p a c hq)

theorem top_bound (D : Div) (b : Ten → PowerSeries K × PowerSeries K)
    (hx : fibre K x ≠ 0) (cop : IsRelPrime (fibre K x) (fibre K y))
    (p a c : ℕ) (hq : 0 < q) :
    finrank K (topImages D b x y p a c hq) + finrank K (highRows D b x q (q*a)) ≤
      finrank K (testRows D b x y q p a c (q*a)) := by
  rw [← symbol_nullities]
  exact Nat.add_le_add_right ((LinearMap.finrank_le_finrank_of_injective
    (topTransfer_injective D b hx cop p a c hq)).trans (Submodule.finrank_map_le _ _)) _

end
end EPI.Incidence.Coble.TwoWeights
