import EPIPaperISexticOriginalSourceStandardCharts
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Every stalk of the actual original source Proj is an integrally
closed domain. This is the normality of the source only. No relative
or absolute normalization comparison is constructed here. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

theorem literalOriginalSourceStandardRing_isDomain (i : Fin 2) :
    IsDomain (Std K (Fin 2) i) :=
  Function.Injective.isDomain (literalOriginalSourceStandardRingIso K i).symm.toRingHom
    (literalOriginalSourceStandardRingIso K i).symm.injective

theorem literalOriginalSourceStandardRing_isIntegrallyClosed (i : Fin 2) :
    IsIntegrallyClosed (Std K (Fin 2) i) :=
  IsIntegrallyClosed.of_equiv (literalOriginalSourceStandardRingIso K i).toRingEquiv

private theorem normalStalk_of_actual_affine_chart {Y : Scheme.{u}} (R : CommRingCat.{u})
    [IsDomain R] [IsIntegrallyClosed R] (j : Spec R ⟶ Y) (hj : IsOpenImmersion j)
    (x : Spec R) :
    IsDomain (Y.presheaf.stalk (j x)) ∧ IsIntegrallyClosed (Y.presheaf.stalk (j x)) := by
  let p : Ideal R := (x : PrimeSpectrum R).asIdeal
  let hp : p.IsPrime := (x : PrimeSpectrum R).isPrime
  let _ : p.IsPrime := hp
  let L := Localization.AtPrime p
  let _ : IsDomain L := IsLocalization.isDomain_of_local_atPrime hp
  let _ : IsIntegrallyClosed L :=
    isIntegrallyClosed_of_isLocalization L p.primeCompl p.primeCompl_le_nonZeroDivisors
  let _ : IsIso (j.stalkMap x) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := j)).mp hj).2 x
  let e : (Y.presheaf.stalk (j x)) ≃+* L :=
    (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv.trans
      (Spec.stalkIso R x).commRingCatIsoToRingEquiv
  exact ⟨Function.Injective.isDomain e.toRingHom e.injective,
    IsIntegrallyClosed.of_equiv e.symm⟩

/-- Normality in its stalkwise meaning on this exact original Proj(K[X,Z]). -/
theorem literalSexticOriginalSource_stalk_isIntegrallyClosedDomain
    (p : Proj (grade K)) :
    IsDomain ((Proj (grade K)).presheaf.stalk p) ∧
      IsIntegrallyClosed ((Proj (grade K)).presheaf.stalk p) := by
  obtain ⟨i, x, hx⟩ := literalOriginalSourceStandard_hits K p
  let R : CommRingCat.{u} := CommRingCat.of (Std K (Fin 2) i)
  let j : Spec R ⟶ Proj (grade K) := literalOriginalSourceStandardInclusion K i
  let _ : IsDomain R := literalOriginalSourceStandardRing_isDomain K i
  let _ : IsIntegrallyClosed R := literalOriginalSourceStandardRing_isIntegrallyClosed K i
  have hh : j x = p := hx
  have ht := normalStalk_of_actual_affine_chart R j
    (literalOriginalSourceStandardInclusion_isOpenImmersion K i) x
  exact (congrArg (fun y : Proj (grade K) =>
    IsDomain ((Proj (grade K)).presheaf.stalk y) ∧
      IsIntegrallyClosed ((Proj (grade K)).presheaf.stalk y)) hh).mp ht

end EPIPaperISexticProj
