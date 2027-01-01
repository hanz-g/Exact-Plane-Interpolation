import EPIPaperIActualOriginalTenCenterProjectiveSupportCover

/-! Distinctness of the actual original labelled point supports over the same K. -/
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalLabelledPointDisjointness

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover

universe u v
variable {K : Type u} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The two affine coordinates are recovered from equality of the same actual
original projective points. The field and the standard chart are unchanged. -/
theorem original_point_eq_forces_coordinates (a b c d : K)
    (x y : Spec (CommRingCat.of K))
    (h : originalPointX₀ a b x = originalPointX₀ c d y) : (a, b) = (c, d) := by
  let f := parameterization K
  let : IsOpenImmersion f := by
    change IsOpenImmersion (parameterization K)
    rw [parameterization_eq_inv_comp_ι K]
    infer_instance
  have hp : affineSpecAt a b x = affineSpecAt c d y := f.isOpenEmbedding.injective (by
    simpa only [originalPointX₀, Scheme.Hom.comp_apply, f] using h)
  have hx : (show PrimeSpectrum K from x).asIdeal = ⊥ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_right (show PrimeSpectrum K from x).isPrime.ne_top
  have hy : (show PrimeSpectrum K from y).asIdeal = ⊥ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_right (show PrimeSpectrum K from y).isPrime.ne_top
  have hK := congrArg (fun z : PrimeSpectrum (Poly₂ K) => z.asIdeal) hp
  change ((show PrimeSpectrum K from x).asIdeal).comap (pointEval a b).toRingHom =
    ((show PrimeSpectrum K from y).asIdeal).comap (pointEval c d).toRingHom at hK
  have hKer : RingHom.ker (pointEval a b).toRingHom = RingHom.ker (pointEval c d).toRingHom := by
    rw [hx, hy] at hK
    exact hK
  have hC (e g r : K) : pointEval e g (MvPolynomial.C r : Poly₂ K) = r :=
    MvPolynomial.aeval_C _ r
  have hVal (j : Fin 2) :
      pointEval a b (MvPolynomial.X j) = pointEval c d (MvPolynomial.X j) := by
    let v : Poly₂ K := MvPolynomial.X j
    let t : Poly₂ K := v - MvPolynomial.C (pointEval a b v)
    have ht : t ∈ RingHom.ker (pointEval a b).toRingHom := by
      apply RingHom.mem_ker.mpr
      change pointEval a b (v - MvPolynomial.C (pointEval a b v)) = 0
      rw [map_sub, hC, sub_self]
    have ht' : t ∈ RingHom.ker (pointEval c d).toRingHom := hKer ▸ ht
    have hz : pointEval c d (v - MvPolynomial.C (pointEval a b v)) = 0 :=
      RingHom.mem_ker.mp ht'
    rw [map_sub, hC] at hz
    exact (sub_eq_zero.mp hz).symm
  have hRead₀ (e g : K) : pointEval e g (MvPolynomial.X (0 : Fin 2)) = e :=
    (MvPolynomial.aeval_X _ _).trans (ite_eq_left rfl)
  have hRead₁ (e g : K) : pointEval e g (MvPolynomial.X (1 : Fin 2)) = g :=
    (MvPolynomial.aeval_X _ _).trans (ite_eq_right (by decide))
  exact Prod.ext ((hRead₀ a b).symm.trans ((hVal 0).trans (hRead₀ c d)))
    ((hRead₁ a b).symm.trans ((hVal 1).trans (hRead₁ c d)))

private theorem support_eq_range (a b : K) :
    ((originalPointX₀ a b).ker.support : Set (originalPlane K)) = Set.range (originalPointX₀ a b) := by
  let m := originalPointX₀ a b
  let _ : IsClosedImmersion m := originalPointX₀_isClosedImmersion a b
  let _ : QuasiCompact m := by
    constructor
    intro V _ _
    exact (Set.toFinite (m ⁻¹' V : Set (PrimeSpectrum K))).isCompact
  change (m.ker.support : Set (originalPlane K)) = Set.range m
  rw [Scheme.Hom.support_ker m, m.isClosedEmbedding.isClosed_range.closure_eq]

theorem original_markKernel_pairwise_disjoint_support
    {ι : Type v} (a b : ι → K) (hd : Function.Injective (fun i => (a i, b i))) :
    Pairwise (fun i j => Disjoint (originalPointX₀ (a i) (b i)).ker.support
      (originalPointX₀ (a j) (b j)).ker.support) := by
  intro i j hij
  apply disjoint_iff_inf_le.mpr
  intro z hz
  change (z ∈ (originalPointX₀ (a i) (b i)).ker.support ∧
    z ∈ (originalPointX₀ (a j) (b j)).ker.support) at hz
  have hi : z ∈ Set.range (originalPointX₀ (a i) (b i)) := support_eq_range (a i) (b i) ▸ hz.1
  have hj : z ∈ Set.range (originalPointX₀ (a j) (b j)) := support_eq_range (a j) (b j) ▸ hz.2
  obtain ⟨x, hx⟩ := hi
  obtain ⟨y, hy⟩ := hj
  exact False.elim (hij (hd (original_point_eq_forces_coordinates _ _ _ _ x y (hx.trans hy.symm))))

end EPIPaperI.OriginalLabelledPointDisjointness
