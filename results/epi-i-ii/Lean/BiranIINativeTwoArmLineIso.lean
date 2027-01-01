import EPINativeSectionNaturality
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! The actual signed native section difference and actual local frame
are transported along a specified isomorphism of the actual modules. -/
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

namespace BiranII.NativeTwoArmLineIso
universe u
set_option autoImplicit false
noncomputable section

def native_frame_from_module_iso {X : Scheme.{u}} {M N : X.Modules}
    (e : M ≅ N) (U : X.Opens)
    (eN : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ N.restrict U.ι) :
    SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι :=
  eN ≪≫ (Scheme.Modules.restrictFunctor U.ι).mapIso e.symm

theorem native_signed_difference_of_module_iso
    {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (U V : X.Opens)
    (h : Function.Surjective (fun z : Γ(N,U) × Γ(N,V) =>
      N.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op z.1 -
      N.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op z.2)) :
    Function.Surjective (fun z : Γ(M,U) × Γ(M,V) =>
      M.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op z.1 -
      M.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op z.2) := by
  let W := U ⊓ V
  let l : W ⟶ U := homOfLE inf_le_left
  let r : W ⟶ V := homOfLE inf_le_right
  intro x
  obtain ⟨⟨u,v⟩,huv⟩ := h (e.hom.app W x)
  change N.presheaf.map l.op u - N.presheaf.map r.op v = e.hom.app W x at huv
  refine ⟨(e.inv.app U u,e.inv.app V v),?_⟩
  change M.presheaf.map l.op (e.inv.app U u) - M.presheaf.map r.op (e.inv.app V v) = x
  have he := ConcreteCategory.congr_hom (congrArg (fun f : M ⟶ M => f.app W) e.hom_inv_id) x
  rw [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,Scheme.Modules.Hom.id_app] at he
  calc
    _ = e.inv.app W (N.presheaf.map l.op u) - e.inv.app W (N.presheaf.map r.op v) :=
      congrArg₂ (· - ·) (EPI.NativeSectionNaturality.app_restrict e.inv l u).symm (EPI.NativeSectionNaturality.app_restrict e.inv r v).symm
    _ = e.inv.app W (N.presheaf.map l.op u - N.presheaf.map r.op v) := (map_sub _ _ _).symm
    _ = e.inv.app W (e.hom.app W x) := congrArg (e.inv.app W) huv
    _ = x := he

end
end BiranII.NativeTwoArmLineIso
