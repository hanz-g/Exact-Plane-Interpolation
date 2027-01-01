module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Sections
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Sections
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Basic
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import all TauCeti.Algebra.Category.ModuleCat.Presheaf.SymmetricPower.Basic
import all TauCeti.Algebra.Category.ModuleCat.SymmetricPower.Basic

/-! The native degree-one inclusion commutes with the actual
sheafification unit, on a general ringed site. This proof deliberately
does not instantiate a scheme, affine section functor, or local frame. -/
public section
namespace EPI.NativeSymmetricLineSheaf
open CategoryTheory TauCeti
open TauCeti.SheafOfModules (ringCatSheaf)
set_option autoImplicit false
noncomputable section
universe u
variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {R : Sheaf J CommRingCat.{u}}

theorem actual_native_symmetric_one_unit
    (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (PresheafOfModulesOfCommRing.symmetricPowerOneIso R.obj).inv.app M.val ≫
        SheafOfModules.symmetricPowerUnit 1 M =
      ((SheafOfModules.symmetricPowerOneIso R).inv.app M).val := by
  let a := (SheafOfModules.symmetricPowerOneIso R).app M
  let p := (PresheafOfModulesOfCommRing.symmetricPowerOneIso R.obj).app M.val
  let P : PresheafOfModules.{u} (ringCatSheaf R).obj :=
    (PresheafOfModulesOfCommRing.symmetricPower 1).obj M.val
  let F := PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)
  let G := SheafOfModules.forget (ringCatSheaf R)
  let η : P ⟶ G.obj (F.obj P) :=
    (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app P
  let e := SheafOfModules.symmetricPowerIso 1 M
  let c : G.obj (F.obj P) ⟶ G.obj ((SheafOfModules.symmetricPower R 1).obj M) :=
    G.map e.inv
  let d : G.obj ((SheafOfModules.symmetricPower R 1).obj M) ⟶ G.obj M :=
    G.map a.hom
  have hc : e.inv ≫ a.hom = F.map p.hom ≫ (TauCeti.SheafOfModules.sheafificationIso _ M).hom := by
    erw [show a.hom = _ from SheafOfModules.symmetricPowerOneIso_hom_app M,
      Iso.inv_hom_id_assoc]
  have h : SheafOfModules.symmetricPowerUnit 1 M ≫ a.hom.val = p.hom := by
    change (η ≫ c) ≫ d = p.hom
    have htri : η ≫ G.map
        (F.map p.hom ≫ (TauCeti.SheafOfModules.sheafificationIso _ M).hom) =
        (show P ⟶ G.obj M from p.hom) :=
      TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
        (R := ringCatSheaf R) (P := P) (M := M) p.hom
    exact (Category.assoc η c d).trans
      ((congrArg (fun k ↦ η ≫ k) (G.map_comp e.inv a.hom).symm).trans
        ((congrArg (fun k ↦ η ≫ G.map k) hc).trans htri))
  let b := (SheafOfModules.forget (ringCatSheaf R)).mapIso a
  change p.inv ≫ SheafOfModules.symmetricPowerUnit 1 M = b.inv
  apply (cancel_mono b.hom).mp
  change (p.inv ≫ SheafOfModules.symmetricPowerUnit 1 M) ≫ a.hom.val = b.inv ≫ b.hom
  rw [Category.assoc, h, p.inv_hom_id, b.inv_hom_id]
  rfl

/-- Evaluating the preceding actual morphism equality gives the
degree-one generator comparison, with the genuine sectionwise map. -/
theorem actual_native_symmetric_one_unit_app
    (M : SheafOfModules.{u} (ringCatSheaf R)) (U : Cᵒᵖ)
    (v : PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U) :
    ((SheafOfModules.symmetricPowerOneIso R).inv.app M).val.app U v =
      (SheafOfModules.symmetricPowerUnit 1 M).app U
        ((ModuleCat.symmetricPower.iso₁
          (PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U)).inv v) := by
  have h := congrArg (fun f ↦ f.app U) (actual_native_symmetric_one_unit M)
  have hv := ConcreteCategory.congr_hom h v
  erw [PresheafOfModules.comp_app, ModuleCat.comp_apply,
    PresheafOfModulesOfCommRing.symmetricPowerOneIso_inv_app_app] at hv
  exact hv.symm

end
end EPI.NativeSymmetricLineSheaf
