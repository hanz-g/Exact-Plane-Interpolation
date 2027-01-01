import EPIActualOpenNativeUnitSectionCoherence
import EPIActualSiteLinearHomModuleSheaf
/-! Same actual module as actual native sheaf Hom(unit,module),
using verified true local section equivalence and restriction. -/
noncomputable section
namespace EPI.ActualNativeUnitLinearHomSheafIso
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X : Scheme.{u}}
private abbrev O := SheafOfModules.unit X.ringCatSheaf
private def localUnitIso (M : X.Modules) (U : X.Opens) :
    M.val.obj (op U) ≅ (nativeLinearHomPresheaf (O (X := X)) M).obj (op U) := by
  letI : Module Γ(X,U) (nativeOpenHomSections (O (X := X)) M U) :=
    nativeOpenHomSectionsModule (O (X := X)) M U
  exact (nativeOpenUnitSectionLinearEquiv M U).toModuleIso

private def nativeUnitPresheafIso (M : X.Modules) :
    M.val ≅ nativeLinearHomPresheaf (O (X := X)) M := by
  refine PresheafOfModules.isoMk (fun U => localUnitIso M (show X.Opens from U.unop)) ?_
  intro U V g
  let U₀ : X.Opens := U.unop
  let V₀ : X.Opens := V.unop
  let g₀ : V₀ ⟶ U₀ := g.unop
  apply ConcreteCategory.hom_ext _ _
  intro m
  exact (nativeOpenUnitSectionLinearEquiv_restrict M g₀ m).symm

def actualNativeUnitLinearHomSheafIso (M : X.Modules) :
    M ≅ nativeLinearHomModuleSheaf (O (X := X)) M :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso (nativeUnitPresheafIso M)

theorem actual_native_unit_linear_Hom_sheaf_iso_apply (M : X.Modules) (U : X.Opens) (s : Γ(M,U)) :
    nativeLinearHomModuleSectionsEquiv (O (X := X)) M U
      ((actualNativeUnitLinearHomSheafIso M).hom.app U s) =
        nativeOpenUnitSectionLinearEquiv M U s := rfl
end EPI.ActualNativeUnitLinearHomSheafIso
