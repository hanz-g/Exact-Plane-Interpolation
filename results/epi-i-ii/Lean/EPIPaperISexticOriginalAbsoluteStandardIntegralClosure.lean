import EPIPaperISexticOriginalAbsoluteStandardGerms
import EPIPaperISexticOriginalSourceNormalAffineSections
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! The real preimage section ring is the integral closure of the real quotient-chart section
ring inside the actual target function field. The identification reads back the original germ,
not an abstract field equivalence. The glued normalization comparison is not used. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] (i : Fin 3)

private abbrev S₁ := literalOriginalAbsStdA K i
private abbrev S₂ := literalOriginalAbsStdB K i
private abbrev F₀ := literalOriginalAbsField K

private abbrev stdToBaseField :
    S₁ K i ⟶ F₀ K :=
  (LiteralSexticQuotientProj K).germToFunctionField (literalOriginalAbsStdOpen K i)

theorem literalOriginalAbsStd_isIntegralClosure [CharZero K] :
    let _ : Algebra (S₁ K i) (S₂ K i) := (literalOriginalAbsStdMap K i).hom.toAlgebra
    let _ : Algebra (S₁ K i) (F₀ K) := (stdToBaseField K i).hom.toAlgebra
    let _ : Algebra (S₂ K i) (F₀ K) := (literalOriginalAbsStdBToField K i).hom.toAlgebra
    IsIntegralClosure (S₂ K i) (S₁ K i) (F₀ K) := by
  let A := S₁ K i
  let B := S₂ K i
  let L := F₀ K
  let f := literalSexticOriginalToQuotient K
  let V := literalOriginalAbsStdSourceOpen K i
  let U := literalOriginalAbsStdOpen K i
  let _ : Algebra A B := (literalOriginalAbsStdMap K i).hom.toAlgebra
  let _ : Algebra A L := (stdToBaseField K i).hom.toAlgebra
  let _ : Algebra B L := (literalOriginalAbsStdBToField K i).hom.toAlgebra
  let _ : IsScalarTower A B L := literalOriginalAbsStdScalarTower K i
  let _ : IsFractionRing B L := literalOriginalAbsStdB_fractionRing K i
  let _ : IsIntegrallyClosed B :=
    literalSexticOriginalSource_affineSections_isIntegrallyClosed K V
      (literalOriginalAbsStdSourceOpen_isAffine K i)
  let _ : IsFinite f := literalSexticOriginalToQuotient_isFinite K
  let _ : Algebra.IsIntegral A B := ⟨f.isIntegral_app U (literalOriginalAbsStdOpen_isAffine K i)⟩
  change IsIntegralClosure B A L
  exact IsIntegralClosure.of_isIntegrallyClosed B A L

def literalOriginalAbsStdIntegralClosureIso [CharZero K] :
    let _ : Algebra (S₁ K i) (S₂ K i) := (literalOriginalAbsStdMap K i).hom.toAlgebra
    let _ : Algebra (S₁ K i) (F₀ K) := (stdToBaseField K i).hom.toAlgebra
    S₂ K i ≃ₐ[S₁ K i] integralClosure (S₁ K i) (F₀ K) := by
  let A := S₁ K i
  let B := S₂ K i
  let L := F₀ K
  let _ : Algebra A B := (literalOriginalAbsStdMap K i).hom.toAlgebra
  let _ : Algebra A L := (stdToBaseField K i).hom.toAlgebra
  let _ : Algebra B L := (literalOriginalAbsStdBToField K i).hom.toAlgebra
  let _ : IsScalarTower A B L := literalOriginalAbsStdScalarTower K i
  let _ : IsIntegralClosure B A L := literalOriginalAbsStd_isIntegralClosure K i
  change B ≃ₐ[A] integralClosure A L
  exact IsIntegralClosure.equiv A B L (integralClosure A L)

theorem literalOriginalAbsStdIntegralClosureIso_val [CharZero K] (b : literalOriginalAbsStdB K i) :
    ((literalOriginalAbsStdIntegralClosureIso K i b) : literalOriginalAbsField K) =
      literalOriginalAbsStdBToField K i b := by
  let A := S₁ K i
  let B := S₂ K i
  let L := F₀ K
  let _ : Algebra A B := (literalOriginalAbsStdMap K i).hom.toAlgebra
  let _ : Algebra A L := (stdToBaseField K i).hom.toAlgebra
  let _ : Algebra B L := (literalOriginalAbsStdBToField K i).hom.toAlgebra
  let _ : IsScalarTower A B L := literalOriginalAbsStdScalarTower K i
  let _ : IsIntegralClosure B A L := literalOriginalAbsStd_isIntegralClosure K i
  exact IsIntegralClosure.algebraMap_equiv A B L (integralClosure A L) b

end EPIPaperISexticProj
