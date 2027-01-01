import Mathlib.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Modules.Sections

/-! Typed local cancellation for one actual included chart frame. This
contains no geometric existence or comparison assumptions beyond the
explicit maps and their canonical coefficient. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

structure NativeIncludedFrameData (X : Scheme.{u}) where
  P : X.Modules
  L : X.Modules
  H : X.Modules
  productInclusion : P ⟶ H
  signedInclusion : L ⟶ H
  sourceFrame : O X ≅ L
  targetFrame : O X ≅ H
  scalar : Γ(X,⊤)
  coefficient : sourceFrame.hom ≫ signedInclusion =
    (O X).globalSectionsSmul scalar ≫ targetFrame.hom
  injectiveTop : Function.Injective (signedInclusion.app ⊤)

namespace NativeIncludedFrameData

theorem comparison_preserves_chosen_frame {X : Scheme.{u}} (D : NativeIncludedFrameData X)
    (e : D.P ⟶ D.L) (he : e ≫ D.signedInclusion = D.productInclusion)
    (a : O X ≅ D.P)
    (ha : a.hom ≫ D.productInclusion =
      (O X).globalSectionsSmul D.scalar ≫ D.targetFrame.hom) :
    a.hom ≫ e = D.sourceFrame.hom := by
  have h : (a.hom ≫ e) ≫ D.signedInclusion = D.sourceFrame.hom ≫ D.signedInclusion :=
    (Category.assoc a.hom e D.signedInclusion).trans
      ((congrArg (fun k => a.hom ≫ k) he).trans (ha.trans D.coefficient.symm))
  apply (Scheme.Modules.unitHomEquivTop (X := X) D.L).injective
  apply D.injectiveTop
  exact congrArg (fun k : O X ⟶ D.H => Scheme.Modules.unitHomEquivTop (X := X) D.H k) h

end NativeIncludedFrameData
end EPI
