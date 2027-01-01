import EPIRigidSectionEquation

/-! The parameter annihilates the entire direct image of the central
structure sheaf. Evaluation at one gives its vanishing on the fibre
and on the closed image of every central divisor. -/
namespace EPI.ExtRow.Thickening
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y Z : Scheme.{u}} (i : Y ⟶ X) (j : Z ⟶ Y) {ε : Γ(X, ⊤)}
  (T : Thickening ε (central i))

include T in
theorem central_zero : i.appTop ε = 0 := by
  have ep : Epi T.p := T.short.epi_g
  have z : globalSectionsSmul (central i) ε = 0 := by
    apply (cancel_epi T.p).mp
    rw [← globalSectionsSmul_naturality,T.parameter,Category.assoc,T.w,comp_zero]
  let a : Γ(central i,⊤) := (1 : Γ(Y,⊤))
  have q := (globalSectionsSmul_app_top_apply (central i) ε a).symm
  rw [z,Scheme.Modules.Hom.zero_app] at q
  change i.appTop ε * (1 : Γ(Y,⊤)) = (0 : Γ(Y,⊤)) at q
  exact (mul_one _).symm.trans q

theorem image_zero (f : Z ⟶ X) [IsClosedImmersion f] (h : f.appTop ε = 0) :
    f.ker.subschemeι.appTop ε = 0 := by
  have w : f.ker.subschemeι = inv f.toImage ≫ f := by
    exact (IsIso.inv_hom_id_assoc f.toImage f.ker.subschemeι).symm.trans
      (congrArg (inv f.toImage ≫ ·) (Scheme.Hom.toImage_imageι f))
  rw [w,Scheme.Hom.comp_appTop,ConcreteCategory.comp_apply,h,map_zero]

include T in
theorem cut_zero [IsClosedImmersion i] [IsClosedImmersion j] :
    (cutInTotal i j).subschemeι.appTop ε = 0 := by
  apply image_zero (j ≫ i)
  rw [Scheme.Hom.comp_appTop,ConcreteCategory.comp_apply,central_zero i T,map_zero]

end
end EPI.ExtRow.Thickening
