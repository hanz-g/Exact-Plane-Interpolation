import EPIActualPolynomialPlaneRationalMarks

/-! Literal original Fin3 affine marked ground sections, with the actual
Option/Fin3 projective label iso used only to transport the already strict
ground and distinctness statements. No changes to the points or labels. -/
namespace BiranII.OriginalFin3AffineRationalMarks
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open BiranII.OriginalTauFirstPlaneLabels EPI.ActualPolynomialPlaneRationalMarks
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

def actualFin3AffineMark (k : Type u) [Field k] (p : k × k) :
    Spec (CommRingCat.of k) ⟶ Proj (planeGrading k) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate p))) ≫ xZeroParameterization k

theorem actual_fin3_affine_mark_over_ground (k : Type u) [Field k] (p : k × k) :
    actualFin3AffineMark k p ≫ Proj.toSpecCoeff (R := k) (planeGrading k) =
      𝟙 (Spec (CommRingCat.of k)) := by
  unfold actualFin3AffineMark
  rw [← actual_polynomial_plane_mark_chart k p,Category.assoc,tau_first_plane_iso_over_ground]
  exact actual_polynomial_plane_mark_over_ground k p

theorem actual_fin3_affine_mark_point_injective (k : Type u) [Field k] :
    Function.Injective (fun p : k × k => actualFin3AffineMark k p (⊥ : PrimeSpectrum k)) := by
  intro p q h
  apply actual_polynomial_plane_mark_point_injective k
  apply (tauFirstPlaneIso k).hom.homeomorph.injective
  have hp : (tauFirstPlaneIso k).hom (actualPolynomialPlaneMark k p (⊥ : PrimeSpectrum k)) =
      actualFin3AffineMark k p (⊥ : PrimeSpectrum k) :=
    congrArg (fun f : Spec (CommRingCat.of k) ⟶ Proj (planeGrading k) =>
      f (⊥ : PrimeSpectrum k)) (actual_polynomial_plane_mark_chart k p)
  have hq : (tauFirstPlaneIso k).hom (actualPolynomialPlaneMark k q (⊥ : PrimeSpectrum k)) =
      actualFin3AffineMark k q (⊥ : PrimeSpectrum k) :=
    congrArg (fun f : Spec (CommRingCat.of k) ⟶ Proj (planeGrading k) =>
      f (⊥ : PrimeSpectrum k)) (actual_polynomial_plane_mark_chart k q)
  exact hp.trans (h.trans hq.symm)

theorem actual_fin3_affine_roster_ground_distinct (k : Type u) [Field k]
    {ι : Type v} (p : ι → k × k) (hp : Function.Injective p) :
    (∀ i, actualFin3AffineMark k (p i) ≫ Proj.toSpecCoeff (R := k) (planeGrading k) =
      𝟙 (Spec (CommRingCat.of k))) ∧
    Function.Injective (fun i => actualFin3AffineMark k (p i) (⊥ : PrimeSpectrum k)) :=
  ⟨fun i => actual_fin3_affine_mark_over_ground k (p i),
    (actual_fin3_affine_mark_point_injective k).comp hp⟩

end
end BiranII.OriginalFin3AffineRationalMarks
