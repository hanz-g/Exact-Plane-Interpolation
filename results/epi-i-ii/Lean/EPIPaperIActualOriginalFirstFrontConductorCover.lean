import EPI.ImageFibers
import EPI.CoblePosition
import EPI.TorsionInfinity
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-! In the actual original binary Proj, the degree-six front coordinate
and literal twenty-branch conductor have no common homogeneous prime.
The proof uses the prescribed marked point coordinate, actual branch
factor, and original irrelevance condition, not a numerical or
closed-point-only test. -/
namespace EPI.Incidence.Coble.FirstNormalNativeConductor
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (e : FieldOfDefinition →+* K)

private theorem original_branch_front_value_ne
    (b : EPI.Incidence.Image.Branch) :
    eval (EPI.Incidence.Image.branch (point e) b)
      (EPI.Incidence.Image.V (point e) 0) ≠ 0 := by
  obtain ⟨j,hj⟩ := Coble.reordered.surjective b.1
  have hMark : EPI.Incidence.Image.mark (point e) b.1 0 ≠ 0 := by
    rw [← hj,← Coble.actual_node]
    exact Coble.chart e j
  obtain ⟨c,hc⟩ := (EPI.Incidence.Image.parameter_mark (opens e) (point_solves e) b).scale
    (EPI.Incidence.Image.mark_ne (opens e) (point_solves e) b.1)
  have hc0 : c ≠ 0 := by
    intro h
    rw [h,zero_smul] at hc
    exact EPI.Incidence.Image.atPair_ne (opens e) (point_solves e)
      (EPI.Incidence.Image.branch_nonzero (opens e) b) hc
  rw [← EPI.Incidence.Image.pull_X,EPI.Incidence.Image.pull_at,eval_X,hc,Pi.smul_apply,smul_eq_mul]
  exact mul_ne_zero hc0 hMark

theorem actual_original_first_front_conductor_cover :
    Proj.basicOpen (homogeneousSubmodule (Fin 2) K) (EPI.Incidence.Image.V (point e) 0) ⊔
      Proj.basicOpen (homogeneousSubmodule (Fin 2) K) (EPI.Incidence.Image.conductor (point e)) = ⊤ := by
  classical
  apply top_unique
  intro p _
  apply Opens.mem_sup.mpr
  by_contra! h
  simp only [Proj.mem_basicOpen,Decidable.not_not] at h
  let I : Ideal (MvPolynomial (Fin 2) K) := p.asHomogeneousIdeal.toIdeal
  let _ : I.IsPrime := p.isPrime
  have hV : EPI.Incidence.Image.V (point e) 0 ∈ I := h.1
  have hC : EPI.Incidence.Image.conductor (point e) ∈ I := h.2
  unfold EPI.Incidence.Image.conductor at hC
  obtain ⟨b,_,hb⟩ := Ideal.IsPrime.prod_mem_iff.mp hC
  let w := EPI.Incidence.Image.branch (point e) b
  obtain ⟨i,hi⟩ := EPI.Incidence.Image.branch_ne (point e) b
  let V := EPI.Incidence.Image.V (point e) 0
  let c : K := eval w V / (w i)^6
  have hc : c ≠ 0 := div_ne_zero (original_branch_front_value_ne K e b) (pow_ne_zero 6 hi)
  have hHom : (V - C c * X i^6).IsHomogeneous (5+1) :=
    (EPI.Incidence.Image.V_degree (point e) 0).sub
      (isHomogeneous_C_mul_X_pow c i 6)
  have hEval : eval w (V - C c * X i^6) = 0 := by
    rw [map_sub,map_mul,map_pow,eval_C,eval_X]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero 6 hi)).symm
  obtain ⟨r,_,hr⟩ := Coble.Torsion.point_factor (d := 5) ⟨i,hi⟩ hHom hEval
  have hDiff : V - C c * X i^6 ∈ I :=
    hr ▸ Ideal.mul_mem_right r I hb
  have hPowMul : C c * X i^6 ∈ I := by
    have h' := I.sub_mem hV hDiff
    rwa [sub_sub_cancel] at h'
  have hPow : (X i : MvPolynomial (Fin 2) K)^6 ∈ I :=
    (I.unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr hc).map C)).mp hPowMul
  have hXi : X i ∈ I := p.isPrime.mem_of_pow_mem 6 hPow
  have hVan : C (w 1) * X 0 - C (w 0) * X 1 ∈ I := hb
  have hBoth : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ∈ I ∧ X (1 : Fin 2) ∈ I := by
    fin_cases i
    · refine ⟨hXi,?_⟩
      have hg := I.mul_mem_left (C (w 1)) hXi
      have hz := I.sub_mem hg hVan
      change C (w 1) * X (0 : Fin 2) - (C (w 1) * X 0 - C (w 0) * X 1) ∈ I at hz
      rw [sub_sub_cancel] at hz
      exact (I.unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr hi).map C)).mp hz
    · refine ⟨?_,hXi⟩
      have hg := I.mul_mem_left (C (w 0)) hXi
      have hz := I.add_mem hVan hg
      change C (w 1) * X 0 - C (w 0) * X 1 + C (w 0) * X (1 : Fin 2) ∈ I at hz
      rw [sub_add_cancel] at hz
      exact (I.unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr hi).map C)).mp hz
  apply p.not_irrelevant_le
  change (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin 2) K)).toIdeal ≤ I
  rw [MvPolynomial.irrelevant_eq_span_X,Ideal.span_le,Set.range_subset_iff]
  intro j
  fin_cases j
  · exact hBoth.1
  · exact hBoth.2

end
end EPI.Incidence.Coble.FirstNormalNativeConductor
