import EPIActualSiteTensorPureSection
import EPISchemeActualIdealTimesModuleTensorSheafificationIso

/-! The actual native named tensor multiplication reads each pure
section as literal multiplication by the included ideal coefficient.
This is compatible with the existing sheafification map, not a
newly chosen bilinear map on a model line. -/
noncomputable section
namespace EPI.ActualSiteTensorSection
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite Scheme.Modules
open EPI.SchemeActualIdealTimesModule
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev PMod (X : Scheme.{u}) := PresheafOfModulesOfCommRing.{u} X.sheaf.obj
private abbrev asP {X : Scheme.{u}} (M : X.Modules) : PMod X := M.val
private abbrev B {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules) : X.Modules :=
  (idealTimesModule I M).toSheafOfModules
private abbrev Raw {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules) :=
  MonoidalCategory.tensorObj (C := PMod X) (asP I.sheaf) (asP M)
private abbrev Sh (X : Scheme.{u}) := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
private abbrev eta {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (Raw I M)

/-- The section of the actual included ideal, explicitly viewed in the
structure ring rather than its unit-module carrier. -/
abbrev actualNativeIncludedIdealValue {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens)
    (s : Γ(I.sheaf,U)) : Γ(X,U) :=
  Scheme.Modules.Hom.app (X := X) I.sheafι U s

def actualNativeSiteTensorIdealMultiplication {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules) :
    siteTensor I.sheaf M ⟶ M :=
  (TauCeti.SheafOfModules.tensorProductIso X.sheaf I.sheaf M).hom ≫
    tensorSheafificationComparison I M ≫ inclusion I M

private theorem actualIdealComparison_on_eta {X : Scheme.{u}}
    (I : X.IdealSheafData) (M : X.Modules) :
    eta I M ≫ (tensorSheafificationComparison I M).val = tensorPresheafToActualProduct I M := by
  change eta I M ≫ ((Sh X).map (tensorPresheafToActualProduct I M) ≫
    (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit.app (B I M)).val = _
  rw [← TauCeti.SheafOfModules.sheafificationIso_hom]
  exact TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
    (R := X.ringCatSheaf) (P := Raw I M) (M := B I M) (tensorPresheafToActualProduct I M)

theorem actual_native_siteTensor_ideal_multiplication_on_pure
    {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules) (U : X.Opens)
    (s : Γ(I.sheaf,U)) (t : Γ(M,U)) :
    (actualNativeSiteTensorIdealMultiplication I M).app U (pureSection I.sheaf M U s t) =
      actualNativeIncludedIdealValue I U s • t := by
  let m : siteTensor I.sheaf M ⟶ B I M := tensorSheafificationComparison I M
  let p : B I M ⟶ M := inclusion I M
  let z : (Raw I M).obj (op U) := s ⊗ₜ[Γ(X,U)] t
  have h₁ : m.app U (pureSection I.sheaf M U s t) =
      (tensorPresheafToActualProduct I M).app (op U) z :=
    congrArg (fun q : Raw I M ⟶ (B I M).val => q.app (op U) z) (actualIdealComparison_on_eta I M)
  have h₂ : p.app U ((tensorPresheafToActualProduct I M).app (op U) z) =
      (tensorPresheafAmbient I M).app (op U) z :=
    congrArg (fun q : Raw I M ⟶ M.val => q.app (op U) z) (tensorPresheafToActualProduct_inclusion I M)
  have h₃ : (tensorPresheafAmbient I M).app (op U) z = actualNativeIncludedIdealValue I U s • t :=
    (LinearMap.congr_fun (tensorPresheafAmbient_app_hom I M U) z).trans
      (productTensorToAmbient_tmul I M U s t)
  have hM : actualNativeSiteTensorIdealMultiplication I M = m ≫ p := by
    change 𝟙 (siteTensor I.sheaf M) ≫ m ≫ p = m ≫ p
    exact Category.id_comp _
  have hVal : (m ≫ p).app U (pureSection I.sheaf M U s t) =
      actualNativeIncludedIdealValue I U s • t := by
    change p.app U (m.app U (pureSection I.sheaf M U s t)) = _
    exact (congrArg (p.app U).hom h₁).trans (h₂.trans h₃)
  exact (congrArg (fun h : siteTensor I.sheaf M ⟶ M =>
    h.app U (pureSection I.sheaf M U s t)) hM).trans hVal

theorem actual_native_siteTensor_two_ideal_multiplication_on_pure
    {X : Scheme.{u}} (I J : X.IdealSheafData) (U : X.Opens)
    (s : Γ(I.sheaf,U)) (t : Γ(J.sheaf,U)) :
    (actualNativeSiteTensorIdealMultiplication I J.sheaf ≫ J.sheafι).app U
      (pureSection I.sheaf J.sheaf U s t) =
      actualNativeIncludedIdealValue I U s * actualNativeIncludedIdealValue J U t := by
  change J.sheafι.app U ((actualNativeSiteTensorIdealMultiplication I J.sheaf).app U
    (pureSection I.sheaf J.sheaf U s t)) = _
  exact (congrArg (J.sheafι.app U).hom
    (actual_native_siteTensor_ideal_multiplication_on_pure I J.sheaf U s t)).trans
      (J.sheafι.app_smul (actualNativeIncludedIdealValue I U s) t)

end EPI.ActualSiteTensorSection
