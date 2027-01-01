import EPIPaperICriticalActualRelativeReesChart
import Mathlib.Tactic.FinCases

/-! The two true Rees homogeneous denominators of a fixed labelled
mark cover where its original separator is invertible. This is a
statement on the same relative Proj, before any reduced base change. -/
namespace EPIPaperI.CriticalActualRelativeReesTwoChartsOverSeparator
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIPaperI.CriticalActualRelativeReesChart
open AlgebraicGeometry
open scoped AlgebraicGeometry
variable {k : Type*} [Field k]

private theorem mem_own_mark_pair (p : Marks k) (i : Fin 10) {z : Plane k}
    (hz : z ∈ mark p i) :
    z ∈ Ideal.span ({axis p i 0, axis p i 1} : Set (Plane k)) := by
  have h : mark p i ≤ Ideal.span ({axis p i 0, axis p i 1} : Set (Plane k)) := by
    unfold mark
    apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    apply Ideal.subset_span
    fin_cases a <;> simp
  exact h hz

private theorem original_separator_mult_degree_one
    (p : Marks k) (i : Fin 10) (z : center p)
    (c d : Plane k) (h : c * axis p i 0 + d * axis p i 1 = z.val) :
    algebraMap (Plane k) (reesAlgebra (center p)) (separator p i) *
        reesAlgebra.monomialDegreeOne z.property =
      algebraMap (Plane k) (reesAlgebra (center p)) c * degreeOne p i 0 +
        algebraMap (Plane k) (reesAlgebra (center p)) d * degreeOne p i 1 := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_algebraMap,
    Polynomial.algebraMap_eq, reesAlgebra.coe_monomialDegreeOne, degreeOne,
    Polynomial.C_mul_monomial]
  rw [← map_add (Polynomial.monomial (R := Plane k) 1)]
  apply congrArg (fun r : Plane k => Polynomial.monomial 1 r)
  rw [← h]
  ring

theorem original_two_chart_points_over_separator (p : Marks k) (i : Fin 10)
    (x : Proj (reesAlgebra.grade (center p)))
    (hs : algebraMap (Plane k) (reesAlgebra (center p)) (separator p i) ∉ x.asHomogeneousIdeal) :
    ∃ a : Fin 2, x ∈ Proj.basicOpen (reesAlgebra.grade (center p)) (degreeOne p i a) := by
  by_contra! h
  have hd (a : Fin 2) : degreeOne p i a ∈ x.asHomogeneousIdeal.toIdeal := by
    have ha := h a
    change ¬ degreeOne p i a ∉ x.asHomogeneousIdeal at ha
    exact not_not.mp ha
  let J := x.asHomogeneousIdeal.toIdeal
  have hj : J.IsPrime := x.isPrime
  have he (z : center p) : reesAlgebra.monomialDegreeOne z.property ∈ J := by
    have hzi : z.val ∈ mark p i := Ideal.mem_iInf.mp z.property i
    obtain ⟨c, d, hc⟩ := Ideal.mem_span_pair.mp (mem_own_mark_pair p i hzi)
    have H := original_separator_mult_degree_one p i z c d hc
    have hm : algebraMap (Plane k) (reesAlgebra (center p)) (separator p i) *
        reesAlgebra.monomialDegreeOne z.property ∈ J := by
      rw [H]
      exact J.add_mem (J.mul_mem_left _ (hd 0)) (J.mul_mem_left _ (hd 1))
    exact (hj.mem_or_mem hm).resolve_left hs
  let s : center p → Plane k := Subtype.val
  have hgen : Ideal.span (Set.range s) = center p := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨z, rfl⟩
      exact z.property
    · intro z hz
      exact Ideal.subset_span ⟨⟨z, hz⟩, rfl⟩
  apply x.not_irrelevant_le
  change (HomogeneousIdeal.irrelevant (reesAlgebra.grade (center p))).toIdeal ≤ J
  rw [reesAlgebra.irrelevant_eq_span_monomialDegreeOne hgen]
  apply Ideal.span_le.mpr
  rintro _ ⟨z, rfl⟩
  exact he z

end EPIPaperI.CriticalActualRelativeReesTwoChartsOverSeparator
