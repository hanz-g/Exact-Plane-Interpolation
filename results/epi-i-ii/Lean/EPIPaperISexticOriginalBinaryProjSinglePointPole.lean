import EPIPaperISexticOriginalBinaryProjAcrossPoleCharts
import EPIPaperISexticOriginalBinaryProjClosedPointCoordinate

/-! A rational function on the original binary Proj can imitate a given
principal part at any one nongeneric point without introducing poles
anywhere else on that same original scheme. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry Polynomial

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
private abbrev P := Proj (grade K)

private theorem originalBinaryProj_regular_atGeneric (r : (P K).functionField) :
    r ∈ originalBinaryProjRegularSubring K (genericPoint (P K)) := by
  obtain ⟨U, hη, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (P K).presheaf
    (x := genericPoint (P K)) r
  exact (originalBinaryProjRegularSubring_mem_iff K _ r).mpr ⟨U, hη, hη, s, hs⟩

variable [IsAlgClosed K]

omit [IsAlgClosed K] in
private theorem originalBinaryProjPolynomialSpec_coordinates_ne_of_points_ne
    (i : Fin 2) (x y : PrimeSpectrum K[X]) (a b : K)
    (hx : ∀ p : K[X], p ∈ x.asIdeal ↔ p.eval a = 0)
    (hy : ∀ p : K[X], p ∈ y.asIdeal ↔ p.eval b = 0)
    (hxy : originalBinaryProjPolynomialSpec K i y ≠ originalBinaryProjPolynomialSpec K i x) :
    b ≠ a := by
  intro e
  subst b
  have h : y = x := PrimeSpectrum.ext (Ideal.ext fun p => (hy p).trans (hx p).symm)
  exact hxy (congrArg (fun z : PrimeSpectrum K[X] => originalBinaryProjPolynomialSpec K i z) h)

theorem originalBinaryProj_function_with_one_prescribed_pole
    (x : P K) (hxη : x ≠ genericPoint (P K)) (r : (P K).functionField) :
    ∃ b : (P K).functionField, b - r ∈ originalBinaryProjRegularSubring K x ∧
      ∀ y : P K, y ≠ x → b ∈ originalBinaryProjRegularSubring K y := by
  by_cases hx : x ∈ originalBinaryProjParameterOpen K 0
  · obtain ⟨z, a, ez, hz⟩ := originalBinaryProjPolynomialSpec_nongeneric_coordinate K 0 x hx hxη
    obtain ⟨n, h, hdeg, hreg⟩ := originalBinaryProjPurePole_exists_regular_remainder K 0 z a hz r
    let b := originalBinaryProjPurePole K 0 a n h
    have hreg' : r - b ∈ originalBinaryProjRegularSubring K x :=
      (congrArg (fun w : P K => r - b ∈ originalBinaryProjRegularSubring K w) ez).mp hreg
    refine ⟨b, ?_, fun y hyx => ?_⟩
    · exact ((congrArg (fun t : (P K).functionField => t ∈ originalBinaryProjRegularSubring K x)
        (neg_sub r b)).mp ((originalBinaryProjRegularSubring K x).neg_mem hreg'))
    by_cases hyη : y = genericPoint (P K)
    · subst y
      exact originalBinaryProj_regular_atGeneric K b
    by_cases hy : y ∈ originalBinaryProjParameterOpen K 0
    · obtain ⟨w, d, ew, hw⟩ := originalBinaryProjPolynomialSpec_nongeneric_coordinate K 0 y hy hyη
      have hzW : originalBinaryProjPolynomialSpec K 0 w ≠ originalBinaryProjPolynomialSpec K 0 z :=
        fun h => hyx (ew.symm.trans (h.trans ez))
      have hda := originalBinaryProjPolynomialSpec_coordinates_ne_of_points_ne K 0 z w a d hz hw hzW
      exact (congrArg (fun v : P K => b ∈ originalBinaryProjRegularSubring K v) ew).mp
        (originalBinaryProjPurePole_regular_at_other_coordinate K 0 w a d n h hw hda)
    · exact originalBinaryProj_finitePurePole_regular_outsideFirstChart K a n h hdeg y hy
  · obtain ⟨z, ez, hz⟩ := originalBinaryProj_outsideFirstChart_has_zero_second_coordinate K x hx
    obtain ⟨n, h, hdeg, hreg⟩ := originalBinaryProjPurePole_exists_regular_remainder K 1 z 0 hz r
    let b := originalBinaryProjPurePole K 1 0 n h
    have hreg' : r - b ∈ originalBinaryProjRegularSubring K x :=
      (congrArg (fun w : P K => r - b ∈ originalBinaryProjRegularSubring K w) ez).mp hreg
    refine ⟨b, ?_, fun y hyx => ?_⟩
    · exact ((congrArg (fun t : (P K).functionField => t ∈ originalBinaryProjRegularSubring K x)
        (neg_sub r b)).mp ((originalBinaryProjRegularSubring K x).neg_mem hreg'))
    have hy : y ∈ originalBinaryProjParameterOpen K 0 := by
      by_contra hn
      exact hyx (originalBinaryProj_outsideFirstChart_subsingleton K y x hn hx)
    exact originalBinaryProj_axisPurePole_regular_onFirstChart K n h hdeg y hy

end EPIPaperISexticProj
