import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
import EPIPaperISexticOriginalCobleOldExceptionalLocalDualEvaluation
import Mathlib.CategoryTheory.HomCongr

/-! Interpret the public sheaf of local linear morphisms on each *true*
open subscheme, using Mathlib's native scheme-over equivalence. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualOpenDualFrame
universe u

/-- The actual local linear-Hom sheaf at U is the native sheaf morphism
type on the open U, not the linear maps on Γ(U) alone. -/
def siteLinearHomNativeOpenEquiv {X : Scheme.{u}} (M N : X.Modules) (U : X.Opens) :
    (M.val.linearHom N).obj.obj (op U) ≃ (M.restrict U.ι ⟶ N.restrict U.ι) := by
  let e := Scheme.Modules.overEquiv U
  let a : e.functor.obj (M.over U) ≅ M.restrict U.ι :=
    (Scheme.Modules.overFunctorEquiv U).app M
  let b : e.functor.obj (N.over U) ≅ N.restrict U.ι :=
    (Scheme.Modules.overFunctorEquiv U).app N
  exact (SheafOfModules.linearHomObjEquiv M N U).trans
    (e.fullyFaithfulFunctor.homEquiv.trans (a.homCongr b))

end EPI.ActualOpenDualFrame
