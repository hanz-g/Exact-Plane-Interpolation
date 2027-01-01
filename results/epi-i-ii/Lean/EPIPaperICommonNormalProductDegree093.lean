import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant
import TauCeti.AlgebraicGeometry.Curves.Morphism
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback.Basic
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Fibers.MorphismProperties

/-! Paper I, Section 2. Degree one on a line and a proper fibrewise isomorphism criterion. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass projectiveLine)
open TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {X Y T S : Scheme.{u}}

section
/-! A degree-one morphism of the projective line is an isomorphism, uniformly in the residue field. -/
variable (g : projectiveLine K ⟶ projectiveLine K) [g.IsOver (Spec (.of K))]

/-- A self-map of the projective line preserving O(1) has degree
one over an arbitrary field, even an imperfect one. -/
theorem degree_one_iso
    (h : LineBundleClass.pullback g (projectiveLine.twistingSheafClass K 1) =
      projectiveLine.twistingSheafClass K 1) : IsIso g := by
  have d := (Scheme.isCurveOver_iff (X:=projectiveLine K) (k:=K)).mp inferInstance
  have : IsDominant g := by
    by_contra b
    have t := g.apply_eq_of_not_isDominant d.2.2.le b
    have r := congrArg (eulerDegree K) h
    rw [pullback_eq_one_of_constant g _ t,eulerDegree_one,projectiveLine.eulerDegree_twistingSheafClass] at r
    exact zero_ne_one r
  have : IsFinite g := g.isFinite_of_isDominant_of_isCurveOver (k:=K)
  have : Flat g := g.flat_of_isDominant_of_smooth (projectiveLine K ↘ Spec (.of K))
  have : IsLocallyNoetherian (projectiveLine K) :=
    LocallyOfFiniteType.isLocallyNoetherian (projectiveLine K ↘ Spec (.of K))
  apply (g.isIso_iff_finrank_eq).mpr
  funext x
  have r := eulerDegree_pullback_of_finrank_eq K g
    (fun y => g.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace y x)
    (projectiveLine.twistingSheafClass K 1)
  rw [h,projectiveLine.eulerDegree_twistingSheafClass,mul_one] at r
  change g.finrank x = 1
  exact_mod_cast r.symm
end

section
/-! Fibrewise isomorphisms via finite flat rank one. -/
variable {A B : Over S} (f : A ⟶ B)

/-- A proper morphism which is an isomorphism on the fibres is
an isomorphism when the source is flat over the base. -/
theorem iso_by_fibres [IsProper f.left] [LocallyOfFinitePresentation f.left] [Flat A.hom]
    (h : ∀ s : S, IsIso ((Over.pullback (S.fromSpecResidueField s)).map f).left) :
    IsIso f.left := by
  have : IsFinite f.left := f.isFinite_left_iff_forall_pullback_fromSpecResidueField.mpr
    (fun s => by have := h s; infer_instance)
  have : Flat f.left := f.flat_left_iff_forall_pullback_fromSpecResidueField.mpr
    (fun s => by have := h s; infer_instance)
  refine f.left.isIso_iff_finrank_eq.mpr (funext
    ((f.finrank_left_eq_iff_forall_pullback_fromSpecResidueField 1).mpr ?_))
  intro s y
  have := h s
  exact congrFun (Scheme.Hom.finrank_eq_one_of_isIso
    ((Over.pullback (S.fromSpecResidueField s)).map f).left) y
end

end
end EPI.Incidence.Coble.NormalPencil
