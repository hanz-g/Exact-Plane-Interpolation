import EPIPaperICommonLiftReadCriterion

/-! A closed field-valued intersection gives exactly one point on each of the two divisors. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter Hartogs BinaryFrame Bridge
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Proj.twistingSheaf
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

variable {X Y Z : Scheme.{u}} {U V : X.Opens} {O P : Y.Opens} {M N : Y.Modules}
  (g : X ⟶ Y) (a : U ≤ g ⁻¹ᵁ O)


open Scheme.IdealSheafData
open Copies (SpecOf)
variable {K : Type u} [Field K] {I J : X.IdealSheafData}

theorem one_support (t : SpecOf K ⟶ X) [IsClosedImmersion t] (e : I ⊔ J = t.ker) :
    ∃ (x : I.subscheme) (w : SpecOf K), I.subschemeι x = t w ∧
      ∀ y : I.subscheme, y ∈ (J.comap I.subschemeι).support → y = x := by
  have v : (I.support : Set X) ∩ J.support = Set.range t := by
    have a : ((I ⊔ J).support : Set X) = Set.range t := by
      rw [e,Scheme.Hom.support_ker,t.isClosedEmbedding.isClosed_range.closure_eq]
    rw [support_sup] at a
    exact a
  let w : SpecOf K := (default : PrimeSpectrum K)
  have a : t w ∈ (I.support : Set X) ∩ J.support := v.symm ▸ Set.mem_range_self w
  obtain ⟨x,h⟩ := show t w ∈ Set.range I.subschemeι from
    (range_subschemeι I).symm ▸ a.1
  refine ⟨x,w,h,fun y m => ?_⟩
  rw [support_comap] at m
  have u : I.subschemeι y ∈ (I.support : Set X) ∩ J.support :=
    ⟨(range_subschemeι I) ▸ Set.mem_range_self y,m⟩
  rw [v] at u
  obtain ⟨r,l⟩ := u
  exact I.subschemeι.isClosedEmbedding.injective
    (l.symm.trans ((congrArg t (show r = w from
      Subsingleton.elim (α:=PrimeSpectrum K) r w)).trans h.symm))

end
end EPI.Incidence.Coble.TwoWeights.Lift
