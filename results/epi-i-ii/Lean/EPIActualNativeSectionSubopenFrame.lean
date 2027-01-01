import EPIActualNativeFrameCoefficient

/-! A native frame specified by a section can be restricted using that
same literal section. Scalar identities of native morphisms persist
on all smaller true opens, without comparing pullback models. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenModuleFrame
open EPI.ActualNativeFrameCoefficient
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualNativeSectionSubopenFrame
universe u
variable {X : Scheme.{u}}
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf

abbrev BasisOn (M : X.Modules) (U : X.Opens) (s : Γ(M,U)) : Prop :=
  ∀ V : X.Opens, ∀ h : V ≤ U,
    Function.Bijective (fun a : Γ(X,V) => a • M.presheaf.map (homOfLE h).op s)

theorem actual_basis_on_smaller_open (M : X.Modules) {U V : X.Opens}
    (h : V ≤ U) (s : Γ(M,U)) (hs : BasisOn M U s) :
    BasisOn M V (M.presheaf.map (homOfLE h).op s) := by
  intro W hw
  have hr : M.presheaf.map (homOfLE hw).op (M.presheaf.map (homOfLE h).op s) =
      M.presheaf.map (homOfLE (hw.trans h)).op s := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  simp only [hr]
  exact hs W (hw.trans h)

def actualNativeSectionSmallerOpenFrame (M : X.Modules) {U V : X.Opens}
    (h : V ≤ U) (s : Γ(M,U)) (hs : BasisOn M U s) :
    O V.toScheme ≅ M.restrict V.ι :=
  frameIso M V (M.presheaf.map (homOfLE h).op s) (actual_basis_on_smaller_open M h s hs)

theorem actualNativeSectionSmallerOpenFrame_hom (M : X.Modules) {U V : X.Opens}
    (h : V ≤ U) (s : Γ(M,U)) (hs : BasisOn M U s) :
    (actualNativeSectionSmallerOpenFrame M h s hs).hom =
      frameHom M V (M.presheaf.map (homOfLE h).op s) :=
  frameIso_hom _ _ _ _

theorem actualNativeSectionSmallerOpenFrame_scalar {M N : X.Modules} (m : M ⟶ N)
    {U V : X.Opens} (h : V ≤ U) (s : Γ(M,U)) (t : Γ(N,U))
    (hs : BasisOn M U s) (ht : BasisOn N U t) (a : Γ(X,U))
    (hm : m.app U s = a • t) :
    (actualNativeSectionSmallerOpenFrame M h s hs).hom ≫ (restrictFunctor V.ι).map m =
      (O V.toScheme).globalSectionsSmul (V.topIso.inv (X.presheaf.map (homOfLE h).op a)) ≫
        (actualNativeSectionSmallerOpenFrame N h t ht).hom := by
  let y : Γ(M,V) := M.presheaf.map (homOfLE h).op s
  let z : Γ(N,V) := N.presheaf.map (homOfLE h).op t
  let c : Γ(X,V) := X.presheaf.map (homOfLE h).op a
  have hNat : m.app V y = N.presheaf.map (homOfLE h).op (m.app U s) :=
    ConcreteCategory.congr_hom (m.mapPresheaf.naturality (homOfLE h).op) s
  have hVal : m.app V y = c • z :=
    hNat.trans ((congrArg (N.presheaf.map (homOfLE h).op) hm).trans
      (N.map_smul (homOfLE h) a t))
  change frameHom M V y ≫ (restrictFunctor V.ι).map m =
    (O V.toScheme).globalSectionsSmul (V.topIso.inv c) ≫ frameHom N V z
  exact (frameHom_comp_native_restrict_map m V y).trans
    ((congrArg (frameHom N V) hVal).trans (frameHom_scalar_coefficient N V z c))

end EPI.ActualNativeSectionSubopenFrame
