import EPIPaperICommonApplicationMarkOverSection
import EPIPaperIScalarDegreeOnePoint

/-! Compare a rational cut with the actual subscheme by equality of kernels, and transport a zero divisor through any line isomorphism. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open ActualSecondGeometry
universe u
attribute [local instance 2100] Field.toCommRing
variable {X Y S B : Scheme.{u}}
open TauCeti.AlgebraicGeometry
open BinaryFrame Branch
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]

theorem rational_cut_iso [IsSeparated (X ↘ Spec (.of K))]
    {I : X.IdealSheafData} (p : RationalSection K I) :
    IsIso (I.subschemeι ≫ X ↘ Spec (.of K)) := by
  have := p.x.isClosedImmersion_of_comp_eq_id p.base
  have e : I.subschemeι.ker = p.x.ker := I.ker_subschemeι.trans p.cut
  let l := IsClosedImmersion.lift I.subschemeι p.x e.le
  have : IsIso l := IsClosedImmersion.isIso_lift _ _ e
  have f : l ≫ I.subschemeι = p.x := IsClosedImmersion.lift_fac _ _ _
  have : IsIso (l ≫ I.subschemeι ≫ X ↘ Spec (.of K)) := by
    rw [← Category.assoc,f,p.base]
    infer_instance
  exact IsIso.of_isIso_comp_left l _

omit [X.Over (Spec (.of K))] in
theorem transported_cut {M : InvertibleSheaf Y} {E : InvertibleSheaf X}
    (q : X ⟶ Y) (j : (Scheme.Modules.pullback q).obj M.obj ≅ E.obj)
    (z : Γ(M.obj,⊤)) :
    E.zeroIdealSheaf (pullVia q j z) = (M.zeroIdealSheaf z).comap q :=
  (((InvertibleSheaf.pullback q).obj M).zeroIdealSheaf_hom_app j
    (q.pullbackSections M.obj ⊤ z)).trans (M.zeroIdealSheaf_pullbackSections q z)

end
end EPI.Incidence.Coble.TwoWeights.Applications
