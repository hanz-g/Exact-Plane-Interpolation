import EPIPaperISexticOriginalBinaryProjDenominatorOpen
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.Algebra.Polynomial.Div

/-! The complement of the original first chart is the actual point whose
second-chart prime is evaluation at zero. No algebraic closure is needed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization
open scoped AlgebraicGeometry Polynomial

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
private abbrev P := Proj (grade K)

set_option backward.isDefEq.respectTransparency false in
theorem originalBinaryProj_secondVariableDenominator :
    originalBinaryProjPolynomialDenominatorOpen K 1 (Polynomial.X : K[X]) =
      originalBinaryProjParameterOpen K 1 ⊓ originalBinaryProjParameterOpen K 0 := by
  let z : Poly K := MvPolynomial.X (1 : Fin 2)
  let x : Poly K := MvPolynomial.X (0 : Fin 2)
  have hz : z ∈ grade K 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K _)
  have hx : x ∈ grade K ((1 : ℕ) • (1 : ℕ)) :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K _)
  have hZ : zIso K (Polynomial.X : K[X]) = zCoord K := Polynomial.aeval_X (zCoord K)
  change (P K).basicOpen (Proj.awayToSection (grade K) z (zIso K Polynomial.X)) = _
  rw [hZ, zCoord]
  exact (Proj.basicOpen_awayToSection_mk (𝒜 := grade K) hz 1 x hx).trans
    (Proj.basicOpen_mul (grade K) z x)

private theorem originalBinaryProj_secondPrime_eval_zero
    (q : PrimeSpectrum K[X]) (hx : (Polynomial.X : K[X]) ∈ q.asIdeal) (p : K[X]) :
    p ∈ q.asIdeal ↔ p.eval 0 = 0 := by
  have hz (f : K[X]) (hf : f.eval 0 = 0) : f ∈ q.asIdeal := by
    have hc : f.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact hf
    obtain ⟨b, rfl⟩ := Polynomial.X_dvd_iff.mpr hc
    exact q.asIdeal.mul_mem_right b hx
  refine ⟨fun hp => ?_, hz p⟩
  by_contra h
  have hs : p - Polynomial.C (p.eval 0) ∈ q.asIdeal :=
    hz _ (by simp only [Polynomial.eval_sub, Polynomial.eval_C, sub_self])
  have hp' := q.asIdeal.sub_mem hp hs
  have hc : Polynomial.C (p.eval 0) ∈ q.asIdeal := by
    rwa [sub_sub_cancel] at hp'
  have hm := q.asIdeal.mul_mem_left (Polynomial.C (p.eval 0)⁻¹) hc
  have h1 : Polynomial.C (p.eval 0)⁻¹ * Polynomial.C (p.eval 0) = 1 :=
    ((map_mul Polynomial.C _ _).symm.trans
      ((congrArg Polynomial.C (inv_mul_cancel₀ h)).trans (map_one Polynomial.C)))
  exact q.isPrime.one_notMem ((congrArg (fun t : K[X] => t ∈ q.asIdeal) h1).mp hm)

theorem originalBinaryProj_outsideFirstChart_has_zero_second_coordinate
    (y : P K) (hy : y ∉ originalBinaryProjParameterOpen K 0) :
    ∃ q : PrimeSpectrum K[X], originalBinaryProjPolynomialSpec K 1 q = y ∧
      ∀ p : K[X], p ∈ q.asIdeal ↔ p.eval 0 = 0 := by
  have ht : y ∈ (⨆ i : Fin 2, originalBinaryProjParameterOpen K i) :=
    (literalOriginalSource_standardCover K).ge (Set.mem_univ y)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ht
  have hV : y ∈ originalBinaryProjParameterOpen K 1 := by
    rcases ((show ∀ i : Fin 2, i = 0 ∨ i = 1 from by decide) i) with rfl | rfl
    · exact (hy hi).elim
    · exact hi
  have hr : y ∈ (originalBinaryProjPolynomialSpec K 1).opensRange :=
    (congrArg (fun U : (P K).Opens => y ∈ U) (originalBinaryProjPolynomialSpec_range K 1)).mpr hV
  obtain ⟨q, hq⟩ := Scheme.Hom.mem_opensRange.mp hr
  have hqX : (Polynomial.X : K[X]) ∈ q.asIdeal := by
    by_contra hn
    have hb : q ∈ PrimeSpectrum.basicOpen (Polynomial.X : K[X]) := hn
    have hy' : originalBinaryProjPolynomialSpec K 1 q ∈
        originalBinaryProjPolynomialDenominatorOpen K 1 (Polynomial.X : K[X]) :=
      (congrArg (fun U : (Spec (CommRingCat.of K[X])).Opens => q ∈ U)
        (originalBinaryProjPolynomialDenominator_preimage K 1 Polynomial.X)).mpr hb
    have hm : originalBinaryProjPolynomialSpec K 1 q ∈
        originalBinaryProjParameterOpen K 1 ⊓ originalBinaryProjParameterOpen K 0 :=
      (congrArg (fun U : (P K).Opens => originalBinaryProjPolynomialSpec K 1 q ∈ U)
        (originalBinaryProj_secondVariableDenominator K)).mp hy'
    have h0 : originalBinaryProjPolynomialSpec K 1 q ∈ originalBinaryProjParameterOpen K 0 :=
      (Opens.mem_inf.mp hm).2
    exact hy (hq ▸ h0)
  exact ⟨q, hq, originalBinaryProj_secondPrime_eval_zero K q hqX⟩

theorem originalBinaryProj_outsideFirstChart_subsingleton
    (y y' : P K) (hy : y ∉ originalBinaryProjParameterOpen K 0)
    (hy' : y' ∉ originalBinaryProjParameterOpen K 0) : y = y' := by
  obtain ⟨q, e, hq⟩ := originalBinaryProj_outsideFirstChart_has_zero_second_coordinate K y hy
  obtain ⟨q', e', hq'⟩ := originalBinaryProj_outsideFirstChart_has_zero_second_coordinate K y' hy'
  have hqq : q = q' := PrimeSpectrum.ext (Ideal.ext fun p => (hq p).trans (hq' p).symm)
  exact e.symm.trans ((congrArg (fun p : PrimeSpectrum K[X] =>
    originalBinaryProjPolynomialSpec K 1 p) hqq).trans e')

end EPIPaperISexticProj
