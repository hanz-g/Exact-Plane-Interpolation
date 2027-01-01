import EPIActualSiteLinearHomOverMap

/-! A section of an actual module on U gives its unit morphism on the
slice over U, compatibly with moving to a smaller slice. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualOpenDualFrame
universe u
variable {X : Scheme.{u}} (B : X.Modules) {U V : X.Opens}

private abbrev O : X.Modules := SheafOfModules.unit X.ringCatSheaf

private def siteUnitSectionComponent (b : Γ(B,U)) (W : (Over U)ᵒᵖ) :
    ((O (X := X)).over U).val.obj W ⟶ (B.over U).val.obj W := by
  change ModuleCat.of Γ(X,W.unop.left) Γ(X,W.unop.left) ⟶ B.val.obj (op W.unop.left)
  let a : Γ(B,W.unop.left) := B.presheaf.map W.unop.hom.op b
  exact ModuleCat.ofHom ((LinearMap.lsmul Γ(X,W.unop.left) Γ(B,W.unop.left)).flip a)

/-- The actual local section `b` acts by multiplication by its
restriction on every member of the slice. -/
def siteUnitSectionHom (b : Γ(B,U)) :
    (O (X := X)).over U ⟶ B.over U where
  val.app W := siteUnitSectionComponent B b W
  val.naturality {W Z} k := by
    apply ConcreteCategory.hom_ext _ _
    intro r
    let a : Γ(X,W.unop.left) := r
    let h := k.unop.left
    change X.presheaf.map h.op a • B.presheaf.map Z.unop.hom.op b =
      B.presheaf.map h.op (a • B.presheaf.map W.unop.hom.op b)
    have hh : h ≫ W.unop.hom = Z.unop.hom := Over.w k.unop
    rw [B.map_smul, ← Functor.map_comp_apply, ← op_comp, hh]

theorem siteUnitSectionHom_app (b : Γ(B,U)) (W : Over U) (r : Γ(X,W.left)) :
    ((siteUnitSectionHom B b).val.app (op W)) r = r • B.presheaf.map W.hom.op b :=
  rfl

/-- The native unit morphism of the restricted section is exactly the
slice restriction of the original unit morphism. -/
theorem siteUnitSectionHom_restrict (f : V ⟶ U) (b : Γ(B,U)) :
    siteOverHomRestrict (O (X := X)) B f (siteUnitSectionHom B b) =
      siteUnitSectionHom B (B.presheaf.map f.op b) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ConcreteCategory.hom_ext _ _
  intro r
  obtain ⟨W⟩ := W
  obtain ⟨P, ⟨⟨⟩⟩, g⟩ := W
  let a : Γ(X,P) := r
  let j : P ⟶ V := g
  let p : Γ(B,P) := B.presheaf.map (j ≫ f).op b
  let q : Γ(B,P) := B.presheaf.map j.op (B.presheaf.map f.op b)
  change a • p = a • q
  have hp : p = q :=
    ConcreteCategory.congr_hom (B.presheaf.map_comp f.op j.op) b
  exact congrArg (fun z : Γ(B,P) => a • z) hp

end EPI.ActualOpenDualFrame
