import EPIPaperISexticOriginalSourceNormal
import EPIPaperISexticOriginalSourceGenericPoint
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-! Nonempty affine sections on the original normal source. The
normality of all actual source stalks is consumed, and the original
affine open immersion compares with the actual localizations. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

theorem literalSexticOriginalSource_affineSections_isIntegrallyClosed
    (U : (Proj (grade K)).Opens) (hU : IsAffineOpen U) [Nonempty U] :
    IsIntegrallyClosed Γ(Proj (grade K), U) := by
  let P := Proj (grade K)
  let R : CommRingCat.{u} := Γ(P, U)
  let _ : IsDomain R := IsIntegral.component_integral U
  change IsIntegrallyClosed R
  apply IsIntegrallyClosed.of_localization_maximal
  intro m _ hm
  let _ : m.IsMaximal := hm
  let hprime : m.IsPrime := hm.isPrime
  let _ : m.IsPrime := hprime
  let x : PrimeSpectrum R := ⟨m, hprime⟩
  let j : Spec R ⟶ P := hU.fromSpec
  have hj : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  let _ : IsIso (j.stalkMap x) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := j)).mp hj).2 x
  let e : (P.presheaf.stalk (j x)) ≃+* Localization.AtPrime m :=
    (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv.trans
      (Spec.stalkIso R x).commRingCatIsoToRingEquiv
  let _ : IsIntegrallyClosed (P.presheaf.stalk (j x)) :=
    (literalSexticOriginalSource_stalk_isIntegrallyClosedDomain K (j x)).2
  exact IsIntegrallyClosed.of_equiv e

end EPIPaperISexticProj
