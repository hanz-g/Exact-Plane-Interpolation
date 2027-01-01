import EPIActualNativeHomLinearIsoConjugation
import EPIActualNativeLinearHomGlobalSections
import EPIActualSiteLinearHomNativeApp

/-! Genuine native local Hom O-module conjugation by actual module
isomorphisms. At every open the map is literal restricted conjugation. -/
noncomputable section
namespace EPI.ActualNativeLinearHomSheafConjugation
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeHomScalar
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X : Scheme.{u}} {A B A' B' : X.Modules}

theorem native_open_Hom_restrict_of_global_map {U V : X.Opens}
    (g : V ⟶ U) (m : A ⟶ B) :
    nativeOpenHomRestrict A B g ((restrictFunctor U.ι).map m) =
      (restrictFunctor V.ι).map m := by
  let H := nativeLinearHomModuleSheaf A B
  let s := nativeGlobalLinearHomSectionsEquiv A B m
  have hU : H.presheaf.map U.leTop.op s = (restrictFunctor U.ι).map m :=
    nativeGlobalLinearHomSectionsEquiv_restrict A B m U
  have hV : H.presheaf.map V.leTop.op s = (restrictFunctor V.ι).map m :=
    nativeGlobalLinearHomSectionsEquiv_restrict A B m V
  rw [← hU,← hV]
  change H.presheaf.map g.op (H.presheaf.map U.leTop.op s) = H.presheaf.map V.leTop.op s
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  exact congrArg (fun k : op (⊤ : X.Opens) ⟶ op V => H.presheaf.map k s) (Subsingleton.elim _ _)

private def localConjugation (e : A' ≅ A) (f : B ≅ B') (U : X.Opens) :
    (nativeLinearHomPresheaf A B).obj (op U) ≅ (nativeLinearHomPresheaf A' B').obj (op U) := by
  letI : Module Γ(X,U) (nativeOpenHomSections A B U) := nativeOpenHomSectionsModule A B U
  letI : Module Γ(X,U) (nativeOpenHomSections A' B' U) := nativeOpenHomSectionsModule A' B' U
  exact (actualNativeHomLinearIsoConjugation U.topIso.inv.hom
    ((restrictFunctor U.ι).mapIso e) ((restrictFunctor U.ι).mapIso f)).toModuleIso

private theorem native_open_Hom_conjugation_naturality
    (e : A' ≅ A) (f : B ≅ B') {U V : X.Opens} (g : V ⟶ U)
    (m : nativeOpenHomSections A B U) :
    (restrictFunctor V.ι).map e.hom ≫ nativeOpenHomRestrict A B g m ≫
      (restrictFunctor V.ι).map f.hom =
    nativeOpenHomRestrict A' B' g
      ((restrictFunctor U.ι).map e.hom ≫ m ≫ (restrictFunctor U.ι).map f.hom) := by
  rw [nativeOpenHomRestrict_comp, nativeOpenHomRestrict_comp,
    native_open_Hom_restrict_of_global_map, native_open_Hom_restrict_of_global_map]

private def nativeLinearHomPresheafConjugationIso (e : A' ≅ A) (f : B ≅ B') :
    nativeLinearHomPresheaf A B ≅ nativeLinearHomPresheaf A' B' := by
  refine PresheafOfModules.isoMk (fun U => localConjugation e f (show X.Opens from U.unop)) ?_
  intro U V g
  let U₀ : X.Opens := U.unop
  let V₀ : X.Opens := V.unop
  let g₀ : V₀ ⟶ U₀ := g.unop
  apply ConcreteCategory.hom_ext _ _
  intro m
  exact native_open_Hom_conjugation_naturality e f g₀ m

def actualNativeLinearHomSheafConjugationIso (e : A' ≅ A) (f : B ≅ B') :
    nativeLinearHomModuleSheaf A B ≅ nativeLinearHomModuleSheaf A' B' :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso (nativeLinearHomPresheafConjugationIso e f)

theorem actual_native_Hom_sheaf_conjugation_apply (e : A' ≅ A) (f : B ≅ B') (U : X.Opens)
    (m : Γ(nativeLinearHomModuleSheaf A B,U)) :
    nativeLinearHomModuleSectionsEquiv A' B' U ((actualNativeLinearHomSheafConjugationIso e f).hom.app U m) =
      (restrictFunctor U.ι).map e.hom ≫ nativeLinearHomModuleSectionsEquiv A B U m ≫
        (restrictFunctor U.ι).map f.hom := rfl

end EPI.ActualNativeLinearHomSheafConjugation
