import EPIActualSiteLinearHomNativeOpens
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-! Actual restriction of the site linear-Hom carrier: use the native
overMap functor and its canonical overFunctor comparison. This is not
restriction of plain Γ-linear maps. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualOpenDualFrame
universe u
variable {X : Scheme.{u}} (M N : X.Modules) {U V W : X.Opens}

/-- The restriction in the slice categories of the actual opens. -/
def siteOverHomRestrict (f : V ⟶ U) (φ : M.over U ⟶ N.over U) :
    M.over V ⟶ N.over V :=
  ((SheafOfModules.overFunctorMap X.ringCatSheaf f).app M).homCongr
    ((SheafOfModules.overFunctorMap X.ringCatSheaf f).app N)
    ((SheafOfModules.overMap X.ringCatSheaf f).map φ)

private theorem siteOverHomRestrict_app (f : V ⟶ U) (g : W ⟶ V)
    (φ : M.over U ⟶ N.over U) (m : M.val.obj (op W)) :
    ((siteOverHomRestrict M N f φ).val.app (op (Over.mk g))) m =
      (φ.val.app (op (Over.mk (g ≫ f)))) m := by
  rfl

/-- Reading the restricted site Hom section equals the actual pullback
of the corresponding sheaf morphism on the smaller slice. -/
theorem siteLinearHomObjEquiv_restrict (f : V ⟶ U)
    (s : (M.val.linearHom N).obj.obj (op U)) :
    SheafOfModules.linearHomObjEquiv M N V ((M.val.linearHom N).obj.map f.op s) =
      siteOverHomRestrict M N f (SheafOfModules.linearHomObjEquiv M N U s) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro Z
  apply ConcreteCategory.hom_ext _ _
  intro m
  obtain ⟨Z⟩ := Z
  obtain ⟨W, ⟨⟨⟩⟩, g⟩ := Z
  exact (SheafOfModules.linearHomObjEquiv_map_app M N f g s m).trans
    (siteOverHomRestrict_app M N f g (SheafOfModules.linearHomObjEquiv M N U s) m).symm

end EPI.ActualOpenDualFrame
