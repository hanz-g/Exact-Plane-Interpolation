import EPIActualPullbackOpenFrame

/-! Native section pullback via the actual scheme-module adjunction.
This is the small nonmonoidal section slice needed for frame
restriction; it is independent of the broader Tau Pullback.Basic
package. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualNativePullbackSections
universe u
variable {X Y Z : Scheme.{u}}

abbrev actualNativePullSection (g : Y ⟶ X) (M : X.Modules) (U : X.Opens) (s : Γ(M,U)) :
    Γ((pullback g).obj M,g ⁻¹ᵁ U) :=
  ((pullbackPushforwardAdjunction g).unit.app M).app U s

theorem actualNativePullSection_restrict (g : Y ⟶ X) (M : X.Modules)
    {U V : X.Opens} (i : V ⟶ U) (s : Γ(M,U)) :
    actualNativePullSection g M V (M.presheaf.map i.op s) =
      ((pullback g).obj M).presheaf.map ((Opens.map g.base).map i).op
        (actualNativePullSection g M U s) :=
  ConcreteCategory.congr_hom (((pullbackPushforwardAdjunction g).unit.app M).mapPresheaf.naturality i.op) s

theorem actualNativePullSection_mul (g : Y ⟶ X) (M : X.Modules)
    (U : X.Opens) (a : Γ(X,U)) (s : Γ(M,U)) :
    actualNativePullSection g M U (a • s) = g.app U a • actualNativePullSection g M U s :=
  Scheme.Modules.Hom.app_smul ((pullbackPushforwardAdjunction g).unit.app M) a s

theorem actualNativePullSection_comp (g : Y ⟶ X) (f : Z ⟶ Y)
    (M : X.Modules) (U : X.Opens) (s : Γ(M,U)) :
    ((pullbackComp f g).inv.app M).app ((f ≫ g) ⁻¹ᵁ U)
      (actualNativePullSection (f ≫ g) M U s) =
    actualNativePullSection f ((pullback g).obj M) (g ⁻¹ᵁ U)
      (actualNativePullSection g M U s) := by
  have h := CategoryTheory.unit_conjugateEquiv
    ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f))
    (pullbackPushforwardAdjunction (f ≫ g)) (pullbackComp f g).inv M
  rw [conjugateEquiv_pullbackComp_inv] at h
  exact (congrArg (fun a ↦ a.app U s) h).symm

abbrev actualNativePullSectionLE (g : Y ⟶ X) (M : X.Modules)
    (U : X.Opens) (V : Y.Opens) (h : V ≤ g ⁻¹ᵁ U) (s : Γ(M,U)) :
    Γ((pullback g).obj M,V) :=
  ((pullback g).obj M).presheaf.map (homOfLE h).op (actualNativePullSection g M U s)

theorem actualNativePullSectionLE_restrict_target (g : Y ⟶ X) (M : X.Modules)
    {U U' : X.Opens} (hUU' : U' ≤ U) (V : Y.Opens) (h : V ≤ g ⁻¹ᵁ U')
    (s : Γ(M,U)) :
    actualNativePullSectionLE g M U' V h (M.presheaf.map (homOfLE hUU').op s) =
      actualNativePullSectionLE g M U V
        (h.trans ((Opens.map g.base).map (homOfLE hUU')).le) s := by
  unfold actualNativePullSectionLE
  rw [actualNativePullSection_restrict, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  have e : homOfLE h ≫ (Opens.map g.base).map (homOfLE hUU') =
      homOfLE (h.trans ((Opens.map g.base).map (homOfLE hUU')).le) := Subsingleton.elim _ _
  rw [e]

theorem actualNativePullSectionLE_restrict_source (g : Y ⟶ X) (M : X.Modules)
    (U : X.Opens) {V V' : Y.Opens} (h : V ≤ g ⁻¹ᵁ U) (hr : V' ≤ V) (s : Γ(M,U)) :
    ((pullback g).obj M).presheaf.map (homOfLE hr).op (actualNativePullSectionLE g M U V h s) =
      actualNativePullSectionLE g M U V' (hr.trans h) s := by
  unfold actualNativePullSectionLE
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

theorem actualNativePullSectionLE_full {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : Y.Modules) (U : Y.Opens) (s : Γ(M,U)) :
    actualNativePullSectionLE f M U (f ⁻¹ᵁ U) le_rfl s = actualNativePullSection f M U s := by
  let V := f ⁻¹ᵁ U
  let j : V ⟶ V := homOfLE le_rfl
  let T := (pullback f).obj M
  let a : Γ(T,V) := actualNativePullSection f M U s
  have hj : j = 𝟙 V := Subsingleton.elim _ _
  change T.presheaf.map j.op a = a
  rw [hj]
  exact ConcreteCategory.congr_hom (T.presheaf.map_id (op V)) a

end EPI.ActualNativePullbackSections
