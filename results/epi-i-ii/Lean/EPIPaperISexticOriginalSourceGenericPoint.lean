import EPIPaperISexticOriginalGlobalChartGlue
import EPIPaperISexticOriginalAChartGenericComparison

/-! The source of the actual original sextic map is integral, and the
previously fixed A-chart zero prime reads back to its actual generic
point. This module does not use the new stalk-map bijection. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

local instance originalAGeneric_sourceChartDomain : IsDomain (SrcA K) :=
  Function.Injective.isDomain (literalRatPointSource K) (literalRatPointSource_injective K)

theorem literalSexticOriginalSource_nonempty : Nonempty (Proj (grade K)) :=
  ⟨literalSourceChartInclusion K 0 (literalOriginalSourceAZero K)⟩

instance literalSexticOriginalSource_isIntegral : IsIntegral (Proj (grade K)) := by
  let _ : Nonempty (Proj (grade K)) := literalSexticOriginalSource_nonempty K
  exact BiranII.nonempty_integral_proj (grade K)

theorem literalOriginalAZero_eq_affineGeneric :
    literalOriginalSourceAZero K = genericPoint (Spec (CommRingCat.of (SrcA K))) := by
  let B : CommRingCat.{u} := CommRingCat.of (SrcA K)
  let _ : IsDomain B := inferInstanceAs (IsDomain (SrcA K))
  have h : genericPoint (Spec B) = (⊥ : PrimeSpectrum B) := genericPoint_eq_bot_of_affine B
  have hz : literalOriginalSourceAZero K = (⊥ : PrimeSpectrum B) := by
    apply PrimeSpectrum.ext
    rfl
  exact hz.trans h.symm

theorem literalOriginalAZero_eq_sourceGeneric :
    literalSourceChartInclusion K 0 (literalOriginalSourceAZero K) =
      genericPoint (Proj (grade K)) := by
  let B : CommRingCat.{u} := CommRingCat.of (SrcA K)
  let _ : IsDomain B := inferInstanceAs (IsDomain (SrcA K))
  let j : Spec B ⟶ Proj (grade K) := literalSourceChartInclusion K 0
  let _ : IsOpenImmersion j := literalSourceChartInclusion_isOpenImmersion K 0
  have h : j (genericPoint (Spec B)) = genericPoint (Proj (grade K)) :=
    genericPoint_eq_of_isOpenImmersion j
  exact (congrArg (fun x : Spec B => j x) (literalOriginalAZero_eq_affineGeneric K)).trans h

end EPIPaperISexticProj
