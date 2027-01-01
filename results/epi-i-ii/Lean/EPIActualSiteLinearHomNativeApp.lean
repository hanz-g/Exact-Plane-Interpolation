import EPIActualSiteLinearHomNativeRestriction

/-! Read the canonical native-open carrier equivalence componentwise.
The smaller ambient open is the actual image of the open subscheme
inclusion, not an independently selected open. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualOpenDualFrame
universe u
variable {X : Scheme.{u}} (M N : X.Modules) (U : X.Opens)

/-- Explicit original component at a genuine smaller open of the true
open scheme, via restriction-app readback. -/
theorem siteLinearHomNativeOpenEquiv_app
    (s : (M.val.linearHom N).obj.obj (op U)) (W : U.toScheme.Opens)
    (m : Γ(M.restrict U.ι,W)) :
    (N.restrictAppIso U.ι W).hom
      (Scheme.Modules.Hom.app (X := U.toScheme) (siteLinearHomNativeOpenEquiv M N U s) W m) =
      (SheafOfModules.linearHomObjEquiv M N U s).val.app
        (op (Over.mk (homOfLE (U.ι_image_le W)))) ((M.restrictAppIso U.ι W).hom m) := by
  rfl

/-- Native smaller-open restriction preserves the same composition. -/
theorem nativeOpenHomRestrict_comp {V : X.Opens} (f : V ⟶ U) {P : X.Modules}
    (φ : M.restrict U.ι ⟶ N.restrict U.ι) (ψ : N.restrict U.ι ⟶ P.restrict U.ι) :
    nativeOpenHomRestrict M P f (φ ≫ ψ) =
      nativeOpenHomRestrict M N f φ ≫ nativeOpenHomRestrict N P f ψ := by
  simp only [nativeOpenHomRestrict, Functor.map_comp]
  exact Iso.homCongr_comp (nativeOpenRestrictComparison M f)
    (nativeOpenRestrictComparison N f) (nativeOpenRestrictComparison P f)
    ((restrictFunctor (X.homOfLE (leOfHom f))).map φ)
    ((restrictFunctor (X.homOfLE (leOfHom f))).map ψ)

end EPI.ActualOpenDualFrame
