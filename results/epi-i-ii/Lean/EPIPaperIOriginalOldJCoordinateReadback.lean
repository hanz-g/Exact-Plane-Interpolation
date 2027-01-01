import EPIPaperIOriginalHistoricalNamedWeightedIdealTransport

/-! Compare the ideals J themselves using the product formula and the images of the two affine
coordinates under each ring map. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry BigOperators

namespace EPIPaperI.OriginalOldJCoordinateReadback

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.OriginalCanonicalMarkedFibreH0

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

open EPIPaperI.OriginalHistoricalNamedWeightedIdealTransport
open EPIPaperI.OriginalLabelledPointDisjointness

theorem original_mark_arrow_eq_of_two_coordinate_values
    {K : Type u} [Field K] (x y : K)
    (m : Spec (CommRingCat.of K) ⟶ originalPlane K) (φ : Poly₂ K →ₐ[K] K)
    (hm : m = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ parameterization K)
    (hx : φ (MvPolynomial.X (0 : Fin 2)) = x)
    (hy : φ (MvPolynomial.X (1 : Fin 2)) = y) :
    m = originalPointX₀ x y := by
  let f (j : Fin 2) : K := if j = 0 then x else y
  have hφ : φ = pointEval x y := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change φ (MvPolynomial.X (0 : Fin 2)) = pointEval x y (MvPolynomial.X (0 : Fin 2))
      have h : pointEval x y (MvPolynomial.X (0 : Fin 2)) = x :=
        MvPolynomial.aeval_X f (0 : Fin 2)
      exact hx.trans h.symm
    · change φ (MvPolynomial.X (1 : Fin 2)) = pointEval x y (MvPolynomial.X (1 : Fin 2))
      have h : pointEval x y (MvPolynomial.X (1 : Fin 2)) = y :=
        MvPolynomial.aeval_X f (1 : Fin 2)
      exact hy.trans h.symm
  exact hm.trans (congrArg
    (fun g : Poly₂ K →ₐ[K] K => Spec.map (CommRingCat.ofHom g.toRingHom) ≫ parameterization K) hφ)

theorem historical_old_weighted_ideal_eq_canonical_from_real_coordinate_readback
    {K : Type u} [Field K] {Yold Y : Scheme.{u}}
    (πold : Yold ⟶ originalPlane K) (π : Y ⟶ originalPlane K) (c : Yold ≅ Y)
    (hπ : c.hom ≫ π = πold)
    (a b : Fin 10 → K) (n : Fin 10 → ℕ)
    (hDistinct : Function.Injective (fun i => (a i, b i)))
    (m : Fin 10 → (Spec (CommRingCat.of K) ⟶ originalPlane K))
    (φ : Fin 10 → (Poly₂ K →ₐ[K] K))
    (hArrow : ∀ i, m i = Spec.map (CommRingCat.ofHom (φ i).toRingHom) ≫ parameterization K)
    (hX : ∀ i, φ i (MvPolynomial.X (0 : Fin 2)) = a i)
    (hY : ∀ i, φ i (MvPolynomial.X (1 : Fin 2)) = b i)
    (Jold : Yold.IdealSheafData)
    (hOld : Jold = (∏ i, (m i).ker ^ n i).comap πold) :
    Jold = (fibreWeightedIdeal π a b n).comap c.hom := by
  let Bold : (originalPlane K).IdealSheafData := ∏ i, (m i).ker ^ n i
  let I : (originalPlane K).IdealSheafData := ⨅ i, (originalPointX₀ (a i) (b i)).ker ^ n i
  have hLabel (i : Fin 10) : m i = originalPointX₀ (a i) (b i) :=
    original_mark_arrow_eq_of_two_coordinate_values (a i) (b i) (m i) (φ i)
      (hArrow i) (hX i) (hY i)
  have hProd : Bold = ∏ i, (originalPointX₀ (a i) (b i)).ker ^ n i :=
    Finset.prod_congr rfl (fun i _ =>
      congrArg (fun j : Spec (CommRingCat.of K) ⟶ originalPlane K => j.ker ^ n i) (hLabel i))
  have hBase : Bold = I :=
    hProd.trans (EPI.SchemeWeightedIdealProducts.prod_powers_eq_iInf_of_pairwise_disjoint_support
      (fun i => (originalPointX₀ (a i) (b i)).ker) n
      (original_markKernel_pairwise_disjoint_support a b hDistinct))
  exact (historical_named_ideal_transport_iff_same_pulled_marked_base
    πold π c hπ a b n hDistinct Jold Bold hOld).2
      (congrArg (fun J : (originalPlane K).IdealSheafData => J.comap πold) hBase)

end EPIPaperI.OriginalOldJCoordinateReadback
