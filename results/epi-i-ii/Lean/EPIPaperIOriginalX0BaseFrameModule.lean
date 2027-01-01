import EPIPaperIOriginalX0BaseFrameCoefficient

/-! Assemble the same coefficient into an actual morphism from the
restricted original twist to the actual unit module of D₊X₀. -/
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalX0BaseFrameModule

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame
open EPIPaperI.OriginalX0BaseFrameCoefficient

noncomputable section
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev U := originalOpen K
abbrev chartTwist (D : ℕ) := (twist K (D : ℤ)).restrict (U K).ι
abbrev planeUnit : (originalPlane K).Modules :=
  SheafOfModules.unit (originalPlane K).ringCatSheaf
abbrev chartRestrictedUnit := (planeUnit K).restrict (U K).ι
abbrev chartUnit : (U K).toScheme.Modules := SheafOfModules.unit (U K).toScheme.ringCatSheaf

/-- First land in the open restriction of the actual ambient unit;
both restrictions use exactly the same scalar restriction. -/
private def coefficientPresheaf (D : ℕ) :
    (chartTwist K D).presheaf ⟶ (chartRestrictedUnit K).presheaf where
  app V := AddCommGrpCat.ofHom
    (coefficientLin K D ((U K).ι_image_le V.unop)).toAddMonoidHom
  naturality V W h := by
    let j : (U K).ι ''ᵁ W.unop ⟶ (U K).ι ''ᵁ V.unop :=
      homOfLE ((U K).ι.image_mono h.unop.le)
    apply ConcreteCategory.hom_ext _ _
    intro s
    change coefficientLin K D ((U K).ι_image_le W.unop)
      ((twist K (D : ℤ)).presheaf.map j.op s) =
        ((originalPlane K).presheaf.map j.op).hom
          (coefficientLin K D ((U K).ι_image_le V.unop) s)
    exact coefficientLin_restrict K D j ((U K).ι_image_le W.unop) ((U K).ι_image_le V.unop) s

private def coefficientToRestrictedUnit (D : ℕ) : chartTwist K D ⟶ chartRestrictedUnit K :=
  (SheafOfModules.fullyFaithfulForget _).preimage <|
    PresheafOfModules.homMk (coefficientPresheaf K D) fun V r s => by
      let f := coefficientLin K D ((U K).ι_image_le V.unop)
      let b : Γ(originalPlane K, (U K).ι ''ᵁ V.unop) :=
        (((U K).ι.appIso V.unop).inv).hom r
      let t : Γ(twist K (D : ℤ), (U K).ι ''ᵁ V.unop) := s
      change f (b • t) = b • f t
      exact f.map_smul b t

/-- The genuine O-module morphism on the original open subscheme. -/
def chartCoefficient (D : ℕ) : chartTwist K D ⟶ chartUnit K :=
  coefficientToRestrictedUnit K D ≫ (restrictUnitIso (U K).ι).hom

/-- On each actual subopen the coefficient is still multiplication by
the same inverse frame, followed by the original structure-ring change. -/
theorem chartCoefficient_app (D : ℕ) (V : (U K).toScheme.Opens) (s : Γ(chartTwist K D, V)) :
    (chartCoefficient K D).app V s =
      ((U K).ι.appIso V).hom.hom
        (coefficientLin K D ((U K).ι_image_le V) ((twist K (D : ℤ)).restrictAppIso (U K).ι V |>.hom s)) :=
  rfl

/-- The restriction of the original X₀ᴰ frame, viewed on the top open of
the actual scheme D₊X₀. -/
def chartFrameTop (D : ℕ) : Γ(chartTwist K D, (⊤ : (U K).toScheme.Opens)) :=
  ((twist K (D : ℤ)).restrictAppIso (U K).ι ⊤).inv
    ((twist K (D : ℤ)).presheaf.map (eqToHom (U K).ι_image_top).op (x₀Frame K D))

/-- The actual morphism g sends the original top frame to one, without
claiming that g is an isomorphism or using any original marked π. -/
theorem chartCoefficient_top_frame (D : ℕ) :
    (chartCoefficient K D).app (⊤ : (U K).toScheme.Opens) (chartFrameTop K D) =
      (1 : Γ(U K, (⊤ : (U K).toScheme.Opens))) := by
  let V : (U K).toScheme.Opens := ⊤
  let L := twist K (D : ℤ)
  let F := x₀Frame K D
  let E := L.restrictAppIso (U K).ι V
  let j : (U K).ι ''ᵁ V ⟶ U K := homOfLE ((U K).ι_image_le V)
  let s := L.presheaf.map j.op F
  have hArrow : eqToHom (U K).ι_image_top = j := Subsingleton.elim _ _
  have hs : E.hom (chartFrameTop K D) = s := by
    change E.hom (E.inv (L.presheaf.map (eqToHom (U K).ι_image_top).op F)) = s
    have he : E.hom (E.inv s) = s := by
      simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using
        ConcreteCategory.congr_hom E.inv_hom_id s
    exact (congrArg (fun k : (U K).ι ''ᵁ V ⟶ U K =>
      E.hom (E.inv (L.presheaf.map k.op F))) hArrow).trans he
  have hF : coefficientLin K D ((U K).ι_image_le V) s = 1 :=
    coefficientLin_frame K D ((U K).ι_image_le V)
  exact (chartCoefficient_app K D V (chartFrameTop K D)).trans
    ((congrArg (fun t : Γ(L, (U K).ι ''ᵁ V) =>
      ((U K).ι.appIso V).hom.hom (coefficientLin K D ((U K).ι_image_le V) t)) hs).trans
      ((congrArg ((U K).ι.appIso V).hom.hom hF).trans (map_one ((U K).ι.appIso V).hom.hom)))

end
end EPIPaperI.OriginalX0BaseFrameModule
