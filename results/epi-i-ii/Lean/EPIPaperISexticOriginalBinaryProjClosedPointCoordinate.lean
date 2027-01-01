import EPIPaperISexticOriginalBinaryProjDenominatorOpen
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Quotient

/-! Every nongeneric point of an actual polynomial chart of the original
binary Proj is read by evaluation at a field element. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry Polynomial

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [IsAlgClosed K]
private abbrev P := Proj (grade K)

theorem originalPolynomialPrime_eval_of_ne_bot
    (q : PrimeSpectrum K[X]) (hq : q.asIdeal ≠ ⊥) :
    ∃ a : K, ∀ p : K[X], p ∈ q.asIdeal ↔ p.eval a = 0 := by
  let g : K[X] := Submodule.IsPrincipal.generator q.asIdeal
  have hg : Ideal.span ({g} : Set K[X]) = q.asIdeal := Ideal.span_singleton_generator _
  have hg0 : g ≠ 0 := fun h => hq (hg.symm.trans (Ideal.span_singleton_eq_bot.mpr h))
  have hmax : q.asIdeal.IsMaximal := _root_.IsPrime.to_maximal_ideal hq
  have hspan : (Ideal.span ({g} : Set K[X])).IsMaximal := hg.symm ▸ hmax
  have hirr : Irreducible g := (Ideal.irreducible_iff_isMaximal_span_singleton hg0).mpr hspan
  have hd : g.degree ≠ 0 := by
    rw [IsAlgClosed.degree_eq_one_of_irreducible K hirr]
    decide
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root g hd
  let h : K[X] := Polynomial.X - Polynomial.C a
  have hh : (Ideal.span ({h} : Set K[X])).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C a)
  have hdvd : h ∣ g := Polynomial.dvd_iff_isRoot.mpr ha
  have hle : q.asIdeal ≤ Ideal.span ({h} : Set K[X]) := by
    rw [← hg]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr hdvd))
  have e : q.asIdeal = Ideal.span ({h} : Set K[X]) := hmax.eq_of_le hh.ne_top hle
  refine ⟨a, fun p => ?_⟩
  rw [e]
  exact Ideal.mem_span_singleton.trans Polynomial.dvd_iff_isRoot

set_option backward.isDefEq.respectTransparency false in
theorem originalBinaryProjPolynomialSpec_nongeneric_coordinate
    (i : Fin 2) (y : P K) (hy : y ∈ originalBinaryProjParameterOpen K i)
    (hη : y ≠ genericPoint (P K)) :
    ∃ (q : PrimeSpectrum K[X]) (a : K), originalBinaryProjPolynomialSpec K i q = y ∧
      ∀ p : K[X], p ∈ q.asIdeal ↔ p.eval a = 0 := by
  let j := originalBinaryProjPolynomialSpec K i
  let B := CommRingCat.of K[X]
  have hj : y ∈ j.opensRange := (congrArg (fun U : (P K).Opens => y ∈ U)
    (originalBinaryProjPolynomialSpec_range K i)).mpr hy
  obtain ⟨q, e⟩ := Scheme.Hom.mem_opensRange.mp hj
  have he : j (⊥ : PrimeSpectrum K[X]) = genericPoint (P K) :=
    (congrArg (fun p : Spec B => j p) (genericPoint_eq_bot_of_affine B).symm).trans
      (genericPoint_eq_of_isOpenImmersion j)
  have hq : q.asIdeal ≠ ⊥ := by
    intro h
    have eq : q = (⊥ : PrimeSpectrum K[X]) := PrimeSpectrum.ext h
    exact hη (e.symm.trans ((congrArg (fun p : Spec B => j p) eq).trans he))
  obtain ⟨a, ha⟩ := originalPolynomialPrime_eval_of_ne_bot K q hq
  exact ⟨q, a, e, ha⟩

end EPIPaperISexticProj
