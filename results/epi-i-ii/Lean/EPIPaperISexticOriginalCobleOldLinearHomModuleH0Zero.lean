import EPIActualSiteLinearHomModuleSheaf
import EPIPaperISexticOriginalCobleOldGlobalLinearHomZero

/-! Vanishing of genuine global module sections of the actual O-module
of native linear morphisms into the original named Γ tensor. The tensor
with the separate dual module is a distinct subsequent comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualOpenDualFrame
universe v u

/-- On the actual site of opens, compatible global sections of a
presheaf of sets are exactly its values on the whole open. -/
def siteSectionsEquivTop {X : Scheme.{u}} (F : X.Opensᵒᵖ ⥤ Type v) :
    F.sections ≃ F.obj (op (⊤ : X.Opens)) where
  toFun s := s.val _
  invFun a :=
    ⟨fun U => F.map U.unop.leTop.op a, fun {U V} f => by
      have h : U.unop.leTop.op ≫ f = V.unop.leTop.op := Subsingleton.elim _ _
      exact (Functor.map_comp_apply F U.unop.leTop.op f a).symm.trans
        (congrArg (fun g : op (⊤ : X.Opens) ⟶ V => F.map g a) h)⟩
  left_inv s := Subtype.ext (funext fun U => s.property U.unop.leTop.op)
  right_inv a := by
    have h : (⊤ : X.Opens).leTop.op = 𝟙 _ := Subsingleton.elim _ _
    change F.map (⊤ : X.Opens).leTop.op a = a
    rw [h]
    exact ConcreteCategory.congr_hom (F.map_id _) a

end EPI.ActualOpenDualFrame

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
open EPI.ActualOpenDualFrame
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev A (t : ℕ) : (Y K).Modules := ((originalCobleOldExceptionalIdeal K)^t).sheaf
private abbrev L (n : ℤ) : (Y K).Modules :=
  (pullback (originalCobleGluedOldProjection K)).obj (Proj.twistingSheaf (planeGrade K) n)
private abbrev T (n : ℤ) : (Y K).Modules :=
  TauCeti.SheafOfModules.tensorProduct (Y K).sheaf
    (originalCobleStrictTransformIdeal K).sheaf (L K n)

/-- The genuine `Γ(-,⊤)` of the original native linear-Hom O-module
vanishes: the only module section is its actual additive zero. -/
theorem originalCobleOld_namedTensor_linearHom_module_H0_eq_zero
    (d : ℕ) (hd : d < 6) (t : ℕ)
    (s : Γ(nativeLinearHomModuleSheaf (A K t) (T K (d : ℤ)),⊤)) : s = 0 := by
  let N := T K (d : ℤ)
  let e : ((A K t).val.linearHom N).obj.sections ≃ Γ(nativeLinearHomModuleSheaf (A K t) N,⊤) :=
    (siteSectionsEquivTop ((A K t).val.linearHom N).obj).trans
      ((siteLinearHomNativeOpenEquiv (A K t) N ⊤).trans
        (nativeLinearHomModuleSectionsEquiv (A K t) N ⊤).symm)
  let h : Unique (((A K t).val.linearHom N).obj.sections) :=
    originalCobleOld_namedSiteTensor_linearHom_globalSections_unique K d hd t
  exact e.symm.injective ((h.uniq (e.symm s)).trans (h.uniq (e.symm 0)).symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
