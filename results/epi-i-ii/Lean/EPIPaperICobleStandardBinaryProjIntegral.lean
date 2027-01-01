import EPIPaperICobleStandardBinaryProjCoefficient
import EPIPaperICobleStandardBinaryProjPolynomialChart
import BiranIINonemptyIntegralProj

/-! The previously verified literal binary Proj has a section over its
actual coefficient spectrum, and is integral over any domain. No Tau
projective-line module or product geometry is imported. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry Polynomial
universe u
variable (D : Type u) [CommRing D]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem standardBinaryProjection_has_section :
    ∃ s : Spec (CommRingCat.of D) ⟶ standardBinaryProj D,
      s ≫ standardBinaryProjection D = 𝟙 _ := by
  let i : Fin 2 := 0
  let A := standardBinaryChartRing D i
  obtain ⟨e, hC, _⟩ := standardBinaryChart_polynomial D i
  let a : A →+* D := (Polynomial.evalRingHom (0 : D)).comp e.toRingHom
  let b : CommRingCat.of D ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap D A)
  let c : CommRingCat.of A ⟶ CommRingCat.of D := CommRingCat.ofHom a
  have hh : b ≫ c = 𝟙 _ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change Polynomial.eval 0 (e (algebraMap D A x)) = x
    rw [hC, Polynomial.eval_C]
  refine ⟨Spec.map c ≫ standardBinaryChartArrow D i, ?_⟩
  have he : standardBinaryChartArrow D i ≫ standardBinaryProjection D = Spec.map b :=
    standardBinaryChartArrow_over D i
  exact (Category.assoc _ _ _).trans ((congrArg (fun t => Spec.map c ≫ t) he).trans
    ((Spec.map_comp b c).symm.trans ((congrArg (fun t => Spec.map t) hh).trans (Spec.map_id _))))

theorem standardBinaryProjection_surjective :
    Function.Surjective (standardBinaryProjection D) := by
  obtain ⟨s,hs⟩ := standardBinaryProjection_has_section D
  intro x
  exact ⟨s x, (Scheme.Hom.comp_apply s (standardBinaryProjection D) x).symm.trans
    (congrArg (fun f : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of D) => f x) hs)⟩

theorem standardBinaryProj_isIntegral [IsDomain D] : IsIntegral (standardBinaryProj D) := by
  let x : Spec (CommRingCat.of D) := Classical.choice inferInstance
  obtain ⟨y,_⟩ := standardBinaryProjection_surjective D x
  let _ : Nonempty (standardBinaryProj D) := ⟨y⟩
  exact BiranII.nonempty_integral_proj (MvPolynomial.homogeneousSubmodule (Fin 2) D)

end EPIPaperI.CobleSecondBlowupChart
