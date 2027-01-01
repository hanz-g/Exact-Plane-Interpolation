import EPIActualOpenNativeUnitSectionCoherence
import EPIActualSiteLinearHomModuleSheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal

/-! Assemble the genuine local dual pairing across the actual opens.
The target is the genuine site linear-Hom module sheaf; its underlying
morphisms are still the native sheaf morphisms on those same opens. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TensorProduct
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct

namespace EPI.ActualOpenDualFrame
universe u
variable {X : Scheme.{u}} (A B : X.Modules)

private abbrev O : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev PMod (X : Scheme.{u}) := PresheafOfModulesOfCommRing.{u} X.sheaf.obj
private abbrev asP (P : X.Modules) : PMod X := P.val

/-- Exact restriction on the pure pairing in the genuine native scalar
modules (the geometric restriction acts on both native sheaf maps). -/
theorem nativeOpenDualTensorEvaluation_restrict_tmul {U V : X.Opens} (f : V ⟶ U)
    (b : Γ(B,U)) (ξ : nativeOpenHomSections A (O (X := X)) U) :
    letI : Module Γ(X,U) (nativeOpenHomSections A (O (X := X)) U) :=
      nativeOpenHomSectionsModule A (O (X := X)) U
    letI : Module Γ(X,V) (nativeOpenHomSections A (O (X := X)) V) :=
      nativeOpenHomSectionsModule A (O (X := X)) V
    nativeOpenDualTensorEvaluation A B V
      (B.presheaf.map f.op b ⊗ₜ[Γ(X,V)] nativeOpenHomRestrict A (O (X := X)) f ξ) =
      nativeOpenHomRestrict A B f (nativeOpenDualTensorEvaluation A B U (b ⊗ₜ[Γ(X,U)] ξ)) := by
  simp only [nativeOpenDualTensorEvaluation_tmul, nativeOpenHomRestrict_comp,
    nativeOpenUnitSectionLinearEquiv_restrict]

/-- The actual raw tensor before sheafification, with the official
native dual as its second factor. -/
abbrev nativeDualTensorPresheaf : PMod X :=
  MonoidalCategory.tensorObj (C := PMod X) (asP B)
    (asP (nativeLinearHomModuleSheaf A (O (X := X))))

private def nativeDualTensorPresheafApp (U : X.Opensᵒᵖ) :
    (nativeDualTensorPresheaf A B).obj U ⟶ (asP (nativeLinearHomModuleSheaf A B)).obj U := by
  letI : Module Γ(X,U.unop) (nativeOpenHomSections A (O (X := X)) U.unop) :=
    nativeOpenHomSectionsModule A (O (X := X)) U.unop
  letI : Module Γ(X,U.unop) (nativeOpenHomSections A B U.unop) :=
    nativeOpenHomSectionsModule A B U.unop
  change ModuleCat.of Γ(X,U.unop)
      (Γ(B,U.unop) ⊗[Γ(X,U.unop)] nativeOpenHomSections A (O (X := X)) U.unop) ⟶
    ModuleCat.of Γ(X,U.unop) (nativeOpenHomSections A B U.unop)
  exact ModuleCat.ofHom (nativeOpenDualTensorEvaluation A B U.unop)

/-- The global presheaf morphism is the same local pairing, not merely
an existence assertion of some maps with the desired codomain. -/
def nativeDualTensorPresheafComparison :
    nativeDualTensorPresheaf A B ⟶ asP (nativeLinearHomModuleSheaf A B) where
  app := nativeDualTensorPresheafApp A B
  naturality {U V} f := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro b ξ
    let _ : Module Γ(X,U.unop) (nativeOpenHomSections A (O (X := X)) U.unop) :=
      nativeOpenHomSectionsModule A (O (X := X)) U.unop
    let _ : Module Γ(X,V.unop) (nativeOpenHomSections A (O (X := X)) V.unop) :=
      nativeOpenHomSectionsModule A (O (X := X)) V.unop
    change nativeOpenDualTensorEvaluation A B V.unop
        (B.presheaf.map f b ⊗ₜ[Γ(X,V.unop)] nativeOpenHomRestrict A (O (X := X)) f.unop ξ) =
      nativeOpenHomRestrict A B f.unop
        (nativeOpenDualTensorEvaluation A B U.unop (b ⊗ₜ[Γ(X,U.unop)] ξ))
    exact nativeOpenDualTensorEvaluation_restrict_tmul A B f.unop b ξ

/-- The presheaf map has exactly the previously defined linear value. -/
theorem nativeDualTensorPresheafComparison_app (U : X.Opens) :
    ((nativeDualTensorPresheafComparison A B).app (op U)).hom =
      nativeOpenDualTensorEvaluation A B U :=
  rfl

end EPI.ActualOpenDualFrame
