import EPIPaperICommonApplicationSectionReadingOnChart

/-! Binary dehomogenization at a field-valued point of either standard affine line. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.Incidence.Coble.ProjCoordinates (space graded lin inclusion dehom affineRead)
open EPI.Incidence.Coble.SectionCurve (form twist patch fraction)
open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.CobleOppositeRuling
open Proj.twistingSheaf BinaryFrame
open EPI.Incidence.Coble.FirstNormalNativeConductor
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {d : ℕ}
open SectionCurve (read_fraction parameter parameter_over)
open ProjCoordinates (single standard)
open EPI.Incidence.Coble.PlaneBlowup (ray)
open EPI.Incidence.Coble.Copies (SpecOf)

open EPI.Incidence.Coble.MarkLine (rationalAt valueAt)
open MvPolynomial


def sample (a : K) : MvPolynomial (Fin 1) K →+* K :=
  (Polynomial.evalRingHom a).comp (single K).toAlgHom.toRingHom

theorem sample_map (i : Fin 2) (a : K) :
    rationalAt i a = ofRing (sample a) ≫ inclusion K i := by
  unfold rationalAt MarkLine.valueAt ProjCoordinates.standard EPI.Incidence.Coble.LineScheme.pull ofRing sample
  rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]

theorem sample_eval (i : Fin 2) (a : K) (F : MvPolynomial (Fin 2) K) :
    sample a (ProjCoordinates.dehom K i F) = eval (ray i a) F := by
  have q : (sample a).comp (ProjCoordinates.dehom K i).toRingHom = eval (ray i a) := by
    ext b
    · have m : single K (ProjCoordinates.dehom K i (C b)) = Polynomial.C b :=
        (congrArg (single K) ((ProjCoordinates.dehom K i).commutes b)).trans
          ((single K).commutes b)
      change Polynomial.eval a (single K (ProjCoordinates.dehom K i (C b))) = _
      rw [m,Polynomial.eval_C,RingHom.comp_apply,eval_C]
    · change Polynomial.eval a (single K (ProjCoordinates.dehom K i (MvPolynomial.X b))) = _
      rw [ProjCoordinates.dehom_X,eval_X]
      fin_cases i <;> fin_cases b <;> simp [ProjCoordinates.pivot,ProjCoordinates.single_zero,
        ProjCoordinates.single_one,PlaneBlowup.ray]
  exact DFunLike.congr_fun q F

end
end EPI.Incidence.Coble.TwoWeights.Applications
