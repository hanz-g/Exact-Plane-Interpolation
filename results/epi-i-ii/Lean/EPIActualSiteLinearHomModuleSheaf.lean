import EPIActualSiteLinearHomOpenModules

/-! The public site linear-Hom sheaf, now with its genuine O-module
structure. The carrier on an open is the actual native Hom; the sheaf
condition is inherited from the pinned sheaf of local linear morphisms. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualOpenDualFrame
universe u
variable {X : Scheme.{u}} (M N : X.Modules)

private abbrev F := (M.val.linearHom N).obj
private abbrev e (U : X.Opens) := siteLinearHomNativeOpenEquiv M N U

private theorem nativeRestrictLinear_via_site {U V : X.Opens} (f : V ⟶ U)
    (φ : nativeOpenHomSections M N U) :
    nativeOpenHomRestrictLinear M N f φ =
      e M N V ((F M N).map f.op ((e M N U).symm φ)) := by
  rw [nativeOpenHomRestrictLinear_apply, siteLinearHomNativeOpenEquiv_restrict]
  rw [Equiv.apply_symm_apply]

private abbrev nativeLinearHomObj (U : X.Opensᵒᵖ) :
    ModuleCat.{u} (X.ringCatSheaf.obj.obj U) := by
  letI : Module Γ(X,U.unop) (nativeOpenHomSections M N U.unop) :=
    nativeOpenHomSectionsModule M N U.unop
  exact ModuleCat.of Γ(X,U.unop) (nativeOpenHomSections M N U.unop)

private def nativeLinearHomMap {U V : X.Opensᵒᵖ} (f : U ⟶ V) :
    nativeLinearHomObj M N U ⟶
      (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map f).hom).obj
        (nativeLinearHomObj M N V) :=
  ModuleCat.semilinearMapAddEquiv (X.ringCatSheaf.obj.map f).hom
    (nativeLinearHomObj M N U) (nativeLinearHomObj M N V)
      (nativeOpenHomRestrictLinear M N f.unop)

/-- The native Hom sections and actual semilinear restrictions form a
presheaf over the original scheme's structure ring. -/
def nativeLinearHomPresheaf : PresheafOfModules.{u} X.ringCatSheaf.obj where
  obj := nativeLinearHomObj M N
  map f := nativeLinearHomMap M N f
  map_id U := by
    apply ConcreteCategory.hom_ext _ _
    intro φ
    change nativeOpenHomRestrictLinear M N (𝟙 U.unop) φ = φ
    rw [nativeRestrictLinear_via_site]
    have h : (F M N).map (𝟙 U) ((e M N U.unop).symm φ) = (e M N U.unop).symm φ :=
      ConcreteCategory.congr_hom ((F M N).map_id U) ((e M N U.unop).symm φ)
    exact (congrArg (e M N U.unop) h).trans ((e M N U.unop).apply_symm_apply φ)
  map_comp {U V W} f g := by
    apply ConcreteCategory.hom_ext _ _
    intro φ
    change nativeOpenHomRestrictLinear M N (f ≫ g).unop φ =
      nativeOpenHomRestrictLinear M N g.unop (nativeOpenHomRestrictLinear M N f.unop φ)
    simp only [nativeRestrictLinear_via_site, Equiv.symm_apply_apply]
    exact congrArg (e M N W.unop)
      (ConcreteCategory.congr_hom ((F M N).map_comp f g) ((e M N U.unop).symm φ))

/-- The pinned sheaf of sets of actual local linear morphisms gives the
underlying presheaf of the newly structured native O-module. -/
def siteLinearHomUnderlyingNativeIso :
    F M N ≅ (nativeLinearHomPresheaf M N).presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u} :=
  NatIso.ofComponents (fun U => (e M N U.unop).toIso) (fun {U V} f => by
    ext s
    exact siteLinearHomNativeOpenEquiv_restrict M N f.unop s)

/-- Actual sheaf of O-modules of local linear morphisms. This is built
from the official linear-Hom sheaf of sets, not a new gluing postulate. -/
def nativeLinearHomModuleSheaf : X.Modules where
  val := nativeLinearHomPresheaf M N
  isSheaf :=
    (Presheaf.isSheaf_iff_isSheaf_forget _ _ (CategoryTheory.forget AddCommGrpCat.{u})).2
      ((Presheaf.isSheaf_of_iso_iff (siteLinearHomUnderlyingNativeIso M N)).1
        (M.val.linearHom N).property)

/-- Native exact carrier readback at an actual open, including top. -/
def nativeLinearHomModuleSectionsEquiv (U : X.Opens) :
    Γ(nativeLinearHomModuleSheaf M N,U) ≃ (M.restrict U.ι ⟶ N.restrict U.ι) :=
  Equiv.refl _

end EPI.ActualOpenDualFrame
