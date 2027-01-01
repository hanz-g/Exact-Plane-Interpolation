import EPIPaperICriticalProjectiveX0WeightFrame
import Mathlib.Algebra.Polynomial.Roots

/-! II Lemma 10.2: a degree-one line at infinity avoiding any given
finite set of actual points of the original projective plane over an
infinite field. Its defining form has the X₀ coefficient one. Actual
homogeneous prime avoidance, not an abstract chosen affine chart. -/
namespace BiranII.OriginalPlaneLinearInfinity
open AlgebraicGeometry CategoryTheory TopologicalSpace
open EPIPaperI.CriticalProjectiveX0WeightFrame
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

def originalPlaneLinearInfinityForm (k : Type u) [Field k] (c : k) : planeGrading k 1 :=
  ⟨∑ j : Fin 3, c^j.val • MvPolynomial.X j,
    (planeGrading k 1).sum_mem (fun j _ =>
      (planeGrading k 1).smul_mem (c^j.val) (MvPolynomial.X_mem_homogeneousSubmodule j))⟩

theorem actual_original_plane_some_variable_not_mem (k : Type u) [Field k]
    (x : Proj (planeGrading k)) :
    ∃ j : Fin 3, MvPolynomial.X j ∉ x.asHomogeneousIdeal.toIdeal := by
  let xs : Fin 3 → MvPolynomial (Fin 3) k := MvPolynomial.X
  have hCov : (⨆ j, Proj.basicOpen (planeGrading k) (xs j)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (planeGrading k) xs
      (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le
  have hx : x ∈ ⨆ j, Proj.basicOpen (planeGrading k) (xs j) :=
    hCov.symm ▸ Opens.mem_top x
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hx
  change MvPolynomial.X j ∉ x.asHomogeneousIdeal.toIdeal at hj
  exact ⟨j,hj⟩

theorem actual_original_plane_linear_infinity_finitely_many_bad (k : Type u) [Field k]
    (x : Proj (planeGrading k)) :
    Set.Finite {c : k | x ∉ Proj.basicOpen (planeGrading k)
      (originalPlaneLinearInfinityForm k c).val} := by
  classical
  let A := MvPolynomial (Fin 3) k
  let I : Ideal A := x.asHomogeneousIdeal.toIdeal
  let _ : I.IsPrime := x.isPrime
  let R := A ⧸ I
  let _ : IsDomain R := inferInstance
  let q : A →+* R := Ideal.Quotient.mk I
  let ρ : k →+* R := q.comp MvPolynomial.C
  have hρ : Function.Injective ρ := ρ.injective
  let F : Polynomial R := ∑ j : Fin 3, Polynomial.monomial j.val (q (MvPolynomial.X j))
  have hCoeff (j : Fin 3) : F.coeff j.val = q (MvPolynomial.X j) := by
    unfold F
    rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single j]
    · exact Polynomial.coeff_monomial_same _ _
    · intro b _ hb
      exact Polynomial.coeff_monomial_of_ne _ (fun h => hb (Fin.ext h.symm))
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have hF : F ≠ 0 := by
    intro h
    obtain ⟨j,hj⟩ := actual_original_plane_some_variable_not_mem k x
    have hzero := congrArg (fun t : Polynomial R => t.coeff j.val) h
    rw [hCoeff,Polynomial.coeff_zero] at hzero
    exact hj (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
  let roots : Set R := {r | F.IsRoot r}
  have hRoots : roots.Finite := Polynomial.finite_setOfPred_isRoot hF
  have hPre : (ρ ⁻¹' roots).Finite := Set.Finite.preimage hρ.injOn hRoots
  apply hPre.subset
  intro c hc
  change F.eval (ρ c) = 0
  have hEval : F.eval (ρ c) = q (originalPlaneLinearInfinityForm k c).val := by
    unfold F
    rw [Polynomial.eval_finsetSum]
    change (∑ j : Fin 3, (Polynomial.monomial j.val (q (MvPolynomial.X j))).eval (ρ c)) =
      q (∑ j : Fin 3, c^j.val • MvPolynomial.X j)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.eval_monomial,MvPolynomial.smul_eq_C_mul,map_mul]
    have hC : q (MvPolynomial.C (c^j.val)) = (ρ c)^j.val := by
      change ρ (c^j.val) = (ρ c)^j.val
      exact map_pow ρ c j.val
    rw [hC]
    exact mul_comm _ _
  rw [hEval]
  have hc' : ¬ ((originalPlaneLinearInfinityForm k c).val ∉ I) := hc
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (not_not.mp hc')

theorem actual_original_plane_linear_infinity_avoids_finite (k : Type u) [Field k] [Infinite k]
    {n : ℕ} (p : Fin n → Proj (planeGrading k)) :
    ∃ c : k, ∀ i : Fin n, p i ∈ Proj.basicOpen (planeGrading k)
      (originalPlaneLinearInfinityForm k c).val := by
  classical
  let S : Set k := ⋃ i : Fin n, {c : k | p i ∉ Proj.basicOpen (planeGrading k)
    (originalPlaneLinearInfinityForm k c).val}
  have hS : S.Finite := Set.finite_iUnion
    (fun i => actual_original_plane_linear_infinity_finitely_many_bad k (p i))
  have hne : S ≠ Set.univ := by
    intro h
    rw [h] at hS
    exact Set.infinite_univ hS
  obtain ⟨c,hc⟩ := (Set.ne_univ_iff_exists_notMem S).mp hne
  refine ⟨c,fun i => ?_⟩
  by_contra h
  exact hc (Set.mem_iUnion.mpr ⟨i,h⟩)

end
end BiranII.OriginalPlaneLinearInfinity
