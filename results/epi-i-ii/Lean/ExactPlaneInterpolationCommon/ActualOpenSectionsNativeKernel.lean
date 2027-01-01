import TauCeti.AlgebraicGeometry.Modules.Sections
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Evaluate the genuine sheaf kernel on any actual open, retaining its
inclusion and its original restriction maps. No exactness of Γ beyond
ordinary left exactness, or of the scheme restriction functor, is needed. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u
namespace ExactPlaneInterpolationCommon
noncomputable section

private abbrev evalOpen (Y : Scheme.{u}) (U : Y.Opens) : Y.Modules ⥤ ModuleCat.{u} Γ(Y, U) :=
  SheafOfModules.evaluation Y.ringCatSheaf (op U)

private instance evalOpenPreservesZero (Y : Scheme.{u}) (U : Y.Opens) :
    (evalOpen Y U).PreservesZeroMorphisms where
  map_zero M N := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x =>
      ConcreteCategory.congr_hom
        (Scheme.Modules.Hom.zero_app (M := M) (N := N) (U := U)) x

private instance evalOpenPreservesLimits (Y : Scheme.{u}) (U : Y.Opens) :
    PreservesFiniteLimits (evalOpen Y U) :=
  SheafOfModules.Finite.evaluationPreservesFiniteLimits Y.ringCatSheaf (op U)

private theorem evalOpen_map_hom {Y : Scheme.{u}} {L R : Y.Modules}
    (q : L ⟶ R) (U : Y.Opens) : ((evalOpen Y U).map q).hom = q.appₗ U := by
  ext x
  rfl

private def nativeKernelOpenIso {Y : Scheme.{u}} {L R : Y.Modules}
    (q : L ⟶ R) (U : Y.Opens) :
    (evalOpen Y U).obj (kernel q) ≅ ModuleCat.of Γ(Y, U) ((evalOpen Y U).map q).hom.ker :=
  PreservesKernel.iso (evalOpen Y U) q ≪≫ ModuleCat.kernelIsoKer ((evalOpen Y U).map q)

private theorem nativeKernelOpenIso_hom_subtype {Y : Scheme.{u}} {L R : Y.Modules}
    (q : L ⟶ R) (U : Y.Opens) :
    (nativeKernelOpenIso q U).hom ≫
      ModuleCat.ofHom ((evalOpen Y U).map q).hom.ker.subtype =
      (evalOpen Y U).map (kernel.ι q) := by
  change ((PreservesKernel.iso (evalOpen Y U) q).hom ≫
      (ModuleCat.kernelIsoKer ((evalOpen Y U).map q)).hom) ≫
        ModuleCat.ofHom ((evalOpen Y U).map q).hom.ker.subtype =
      (evalOpen Y U).map (kernel.ι q)
  rw [Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype,
    PreservesKernel.iso_hom, kernelComparison_comp_ι]

/-- The genuine sheaf kernel evaluated at U is the linear kernel of the
genuine component of q on U, over the actual ring Γ(Y,U). -/
def actualOpenSectionsOfNativeKernel {Y : Scheme.{u}} {L R : Y.Modules}
    (q : L ⟶ R) (U : Y.Opens) : Γ(kernel q, U) ≃ₗ[Γ(Y, U)] (q.appₗ U).ker :=
  (nativeKernelOpenIso q U).toLinearEquiv.trans
    (LinearEquiv.ofEq _ _ (congrArg LinearMap.ker (evalOpen_map_hom q U)))

/-- This equivalence respects the original kernel inclusion on U. -/
theorem actualOpenSectionsOfNativeKernel_val {Y : Scheme.{u}} {L R : Y.Modules}
    (q : L ⟶ R) (U : Y.Opens) (s : Γ(kernel q, U)) :
    ((actualOpenSectionsOfNativeKernel q U s : (q.appₗ U).ker) : Γ(L, U)) =
      (kernel.ι q).app U s := by
  exact ConcreteCategory.congr_hom (nativeKernelOpenIso_hom_subtype q U) s

/-- Naturality under the actual restriction V → U. The values sit in the
ambient module on V; their subtype equality is then forced by this formula. -/
theorem actualOpenSectionsOfNativeKernel_restrict {Y : Scheme.{u}} {L R : Y.Modules}
    (q : L ⟶ R) {U V : Y.Opens} (j : V ⟶ U) (s : Γ(kernel q, U)) :
    ((actualOpenSectionsOfNativeKernel q V ((kernel q).presheaf.map j.op s) :
        (q.appₗ V).ker) : Γ(L, V)) =
      L.presheaf.map j.op
        ((actualOpenSectionsOfNativeKernel q U s : (q.appₗ U).ker) : Γ(L, U)) := by
  rw [actualOpenSectionsOfNativeKernel_val, actualOpenSectionsOfNativeKernel_val]
  simpa only [Scheme.Modules.mapPresheaf_app] using
    (Scheme.Modules.Hom.mapPresheaf (kernel.ι q)).naturality_apply j.op s

end
end ExactPlaneInterpolationCommon
