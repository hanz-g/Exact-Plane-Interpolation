import EPIPaperISexticOriginalCobleDVRSecondWActualHorizontalLaurent
import EPIPaperISexticOriginalCobleDVRSecondWActualVerticalLaurent
import EPIPaperISexticOriginalCobleDVRSecondWProductChartRank

/-! On the genuine original W, the actual framed overlapped charts are
enough for the original finite-dimensional bound. This removes the
need to postulate matching polynomial maps. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry Polynomial

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev C (d t : ℕ) := OriginalCobleActualWPolynomialFrameChart K v d t
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K v) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K v)
private abbrev A (t : ℕ) := (AW K v).obj (originalCobleDVRSecondExtendingSource K v t)
private abbrev B (d : ℕ) := (AW K v).obj (originalCobleDVRSecondExtendingTarget K v d (d/6))
private abbrev F := FractionRing (PowerSeries K)
private abbrev ig := (originalCobleDVRSecondGenericOpen K v).ι
private abbrev Ag (t : ℕ) := (originalCobleDVRSecondExtendingSource K v t).restrict (ig K v)
private abbrev Bg (d : ℕ) := (originalCobleDVRSecondExtendingTarget K v d (d/6)).restrict (ig K v)

def originalCobleWProductChartReadback_of_actual_framed_overlaps
    (d t h : ℕ) (P₀ Py Pz : C K v d t)
    (hy : OriginalCobleWActualHorizontalFramedOverlap K v d t h P₀ Py)
    (hz : OriginalCobleWActualVerticalFramedOverlap K v d t P₀ Pz) :
    OriginalCobleDVRSecondWProductChartReadback K v d t h where
  horizontalDegree_readback := hy.degree_eq
  at00 := originalCobleActualWPolynomialReadback K v d t P₀
  atYInfinity := originalCobleActualWPolynomialReadback K v d t Py
  atZInfinity := originalCobleActualWPolynomialReadback K v d t Pz
  at00_injective := originalCobleActualWPolynomialReadback_injective K v d t P₀
  horizontal_matches := originalCobleW_native_horizontal_laurent_match K v d t h P₀ Py hy
  vertical_matches := originalCobleW_native_vertical_laurent_match K v d t P₀ Pz hz

theorem originalCobleW_native_finrank_bound_of_actual_affine_overlaps
    (d t h : ℕ) (P₀ Py Pz : C K v d t)
    (hy : OriginalCobleWActualHorizontalFramedOverlap K v d t h P₀ Py)
    (hz : OriginalCobleWActualVerticalFramedOverlap K v d t P₀ Pz) :
    letI := originalCobleExtensionWHomModule K v d t
    FiniteDimensional K (A K v t ⟶ B K v d) ∧
      Module.finrank K (A K v t ⟶ B K v d) ≤ (h+1)*(d/6+1) :=
  originalCoble_extending_actual_W_finite_and_dimension_bound_of_chart_readback K v d t h
    (originalCobleWProductChartReadback_of_actual_framed_overlaps K v d t h P₀ Py Pz hy hz)

theorem originalCoble_generic_Hom_finrank_bound_of_actual_W_affine_overlaps
    (d t h : ℕ) (P₀ Py Pz : C K v d t)
    (hy : OriginalCobleWActualHorizontalFramedOverlap K v d t h P₀ Py)
    (hz : OriginalCobleWActualVerticalFramedOverlap K v d t P₀ Pz) :
    letI := originalCobleExtendingGenericFractionModule K v d (d/6) t
    FiniteDimensional (F K) (Ag K v t ⟶ Bg K v d) ∧
      Module.finrank (F K) (Ag K v t ⟶ Bg K v d) ≤ (h+1)*(d/6+1) :=
  originalCoble_extending_generic_Hom_dimension_bound_of_W_product_chart K v d t h
    (originalCobleWProductChartReadback_of_actual_framed_overlaps K v d t h P₀ Py Pz hy hz)

end EPIPaperISexticProj.E0AlgebraicSpecialization
