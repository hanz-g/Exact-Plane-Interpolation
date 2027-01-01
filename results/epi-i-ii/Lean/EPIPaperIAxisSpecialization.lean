import EPIPaperIAxisLifts

/-! Restrict a regular one-parameter radial lift to its closed point to get the reciprocal formula even when both radii vanish. -/
namespace EPI.Incidence.Coble.MarkLine
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]

open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.RadialChart EPI.Incidence.Coble.PlaneBlowup
open MvPolynomial
attribute [local instance 2100] Field.toCommRing
variable {U : Ten → Fin 2 → K} {j : Ten}
variable (d : Separated U) (L : ProjectiveMarks.Window U j) (i : Fin 2)

variable {A : Type u} [CommRing A] [Algebra K A]

open EPI.Incidence.Coble.ProjCoordinates (single single_X)
open EPI.Incidence.Coble.LineScheme (pull)

theorem specialization (r : Polynomial A) (h : Polynomial.eval 0 r = 0)
    (s : Polynomial K →ₐ[K] A) :
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) ≫
      Spec.map (CommRingCat.ofHom (radialMap K r (Polynomial.C (s Polynomial.X)))) =
      pull s ≫ pull (single K).toAlgHom ≫ zeroLine K := by
  unfold LineScheme.pull zeroLine
  rw [← Spec.map_comp,← Spec.map_comp,← Spec.map_comp,
    ← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
  congr 2
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,radialMap_C,RingHom.comp_apply,RingHom.comp_apply,cut_C]
    change Polynomial.eval 0 (Polynomial.C (algebraMap K A c)) = s (single K (algebraMap K (Linear K) c))
    rw [Polynomial.eval_C,AlgEquiv.commutes,AlgHom.commutes]
  intro m
  rw [RingHom.comp_apply,radialMap_X,RingHom.comp_apply,RingHom.comp_apply]
  fin_cases m
  · change Polynomial.eval 0 r = s (single K (ExceptionalLine.cut K (X 0)))
    rw [cut_zero,map_zero,map_zero,h]
  change Polynomial.eval 0 (Polynomial.C (s Polynomial.X)) = s (single K (ExceptionalLine.cut K (X 1)))
  rw [cut_one,Polynomial.eval_C,single_X]

theorem reciprocal (s t : Polynomial K →ₐ[K] A)
    (h : s Polynomial.X * t Polynomial.X = 1) :
    (pull s ≫ pull (single K).toAlgHom ≫ zeroLine K) ≫ RadialChart.chart K 0 =
      (pull t ≫ pull (single K).toAlgHom ≫ zeroLine K) ≫ RadialChart.chart K 1 := by
  have w : Polynomial.C (s Polynomial.X) * Polynomial.C (t Polynomial.X) = 1 := by
    rw [← map_mul,h,map_one]
  rw [← specialization Polynomial.X (by rw [Polynomial.eval_X]) s,
    ← specialization (Polynomial.X * Polynomial.C (s Polynomial.X))
      (by rw [Polynomial.eval_mul,Polynomial.eval_X,zero_mul]) t,
    Category.assoc,Category.assoc,lifted_pair K _ _ _ w Polynomial.isRegular_X.left]

end
end EPI.Incidence.Coble.MarkLine
