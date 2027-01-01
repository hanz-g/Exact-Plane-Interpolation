import EPIPaperISexticOriginalSourceStandardCharts
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.Algebra.Polynomial.Laurent

/-! The actual two standard opens of the original binary Proj and their
common localization, followed by the Laurent constant comparison used
once their coordinate reads are known. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite HomogeneousLocalization
open scoped AlgebraicGeometry Polynomial

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private abbrev sourceX (i : Fin 2) : Poly K := MvPolynomial.X i

private theorem sourceX_degreeOne (i : Fin 2) : sourceX K i ∈ grade K 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i)

abbrev OriginalSourceXZCoordinateRing :=
  Away (grade K) (sourceX K 0 * sourceX K 1)

def originalSourceXZRingFromX :
    Std K (Fin 2) (0 : Fin 2) →+* OriginalSourceXZCoordinateRing K :=
  awayMap (grade K) (sourceX_degreeOne K 1) rfl

def originalSourceXZRingFromZ :
    Std K (Fin 2) (1 : Fin 2) →+* OriginalSourceXZCoordinateRing K :=
  awayMap (grade K) (sourceX_degreeOne K 0) (mul_comm _ _)

set_option backward.isDefEq.respectTransparency false in
theorem originalSourceXZSpecArrows_samePlane :
    Spec.map (CommRingCat.ofHom (originalSourceXZRingFromX K)) ≫
      literalOriginalSourceStandardInclusion K 0 =
    Spec.map (CommRingCat.ofHom (originalSourceXZRingFromZ K)) ≫
      literalOriginalSourceStandardInclusion K 1 := by
  let x := sourceX K 0
  let z := sourceX K 1
  let hz := sourceX_degreeOne K 1
  let hx := sourceX_degreeOne K 0
  let hprod : x * z ∈ grade K 2 := SetLike.mul_mem_graded hx hz
  let j := Proj.awayι (grade K) (x * z) hprod (by decide)
  have h₀ : Spec.map (CommRingCat.ofHom (originalSourceXZRingFromX K)) ≫
      literalOriginalSourceStandardInclusion K 0 = j :=
    Proj.SpecMap_awayMap_awayι (grade K) hx Nat.zero_lt_one hz rfl
  have h₁ : Spec.map (CommRingCat.ofHom (originalSourceXZRingFromZ K)) ≫
      literalOriginalSourceStandardInclusion K 1 = j :=
    Proj.SpecMap_awayMap_awayι (grade K) hz Nat.zero_lt_one hx (mul_comm x z)
  exact h₀.trans h₁.symm

def originalSourceGlobalChartRingRead (i : Fin 2) :
    Γ(Proj (grade K), ⊤) ⟶ CommRingCat.of (Std K (Fin 2) i) :=
  (literalOriginalSourceStandardInclusion K i).appTop ≫ (Scheme.ΓSpecIso _).hom

set_option backward.isDefEq.respectTransparency false in
theorem originalSourceGlobalChartRingRead_XZ :
    originalSourceGlobalChartRingRead K 0 ≫ CommRingCat.ofHom (originalSourceXZRingFromX K) =
      originalSourceGlobalChartRingRead K 1 ≫ CommRingCat.ofHom (originalSourceXZRingFromZ K) := by
  let r₀ := CommRingCat.ofHom (originalSourceXZRingFromX K)
  let r₁ := CommRingCat.ofHom (originalSourceXZRingFromZ K)
  let i := (Scheme.ΓSpecIso (CommRingCat.of (OriginalSourceXZCoordinateRing K))).hom
  have hj (j' : Fin 2) (r : CommRingCat.of (Std K (Fin 2) j') ⟶
      CommRingCat.of (OriginalSourceXZCoordinateRing K)) :
      originalSourceGlobalChartRingRead K j' ≫ r =
        (Spec.map r ≫ literalOriginalSourceStandardInclusion K j').appTop ≫ i := by
    let a := literalOriginalSourceStandardInclusion K j'
    change (a.appTop ≫ (Scheme.ΓSpecIso _).hom) ≫ r = _
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun b => a.appTop ≫ b) (Scheme.ΓSpecIso_naturality r).symm).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (fun b => b ≫ i) (Scheme.Hom.comp_appTop (Spec.map r) a).symm)))
  exact (hj 0 r₀).trans ((congrArg
    (fun h : Spec (CommRingCat.of (OriginalSourceXZCoordinateRing K)) ⟶ Proj (grade K) =>
      h.appTop ≫ i) (originalSourceXZSpecArrows_samePlane K)).trans (hj 1 r₁).symm)

private theorem originalSourceLaurent_trunc_inversion (q : K[X]) :
    LaurentPolynomial.trunc (LaurentPolynomial.invert q.toLaurent) =
      Polynomial.C (q.coeff 0) := by
  refine q.induction_on' ?_ ?_
  · intro f g hf hg
    simp only [map_add, Polynomial.coeff_add, hf, hg]
  · intro n a
    by_cases hn : n = 0
    · subst n
      rw [Polynomial.monomial_zero_left, Polynomial.coeff_C_zero,
        Polynomial.toLaurent_C, LaurentPolynomial.invert_C]
      exact (congrArg LaurentPolynomial.trunc (Polynomial.toLaurent_C a).symm).trans
        (Polynomial.trunc_toLaurent (Polynomial.C a))
    · have hp : ¬ (0 : ℤ) ≤ -(n : ℤ) := by omega
      rw [Polynomial.toLaurent_C_mul_T, map_mul, LaurentPolynomial.invert_C,
        LaurentPolynomial.invert_T, LaurentPolynomial.trunc_C_mul_T, ite_eq_right hp,
        Polynomial.coeff_monomial_of_ne a (Ne.symm hn), map_zero]

theorem originalSourceLaurent_matching_constant (p q : K[X])
    (h : p.toLaurent = LaurentPolynomial.invert q.toLaurent) :
    p = Polynomial.C (q.coeff 0) :=
  (Polynomial.trunc_toLaurent p).symm.trans
    ((congrArg LaurentPolynomial.trunc h).trans (originalSourceLaurent_trunc_inversion K q))

end EPIPaperISexticProj
