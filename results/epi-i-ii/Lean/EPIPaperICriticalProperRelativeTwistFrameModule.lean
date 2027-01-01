import EPIPaperICriticalProperRelativeTwistFrame
import TauCeti.AlgebraicGeometry.Modules.Sections

/-! The actual X₀ coefficient on all subopens is a module isomorphism
on the original scheme D₊X₀, over the original arbitrary coefficient ring.
Its inverse sends one to the same literal X₀ᴰ frame. -/
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPIPaperI.CriticalProperRelativeTwistFrameModule

open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame

set_option autoImplicit false
noncomputable section
universe u
variable (R : Type u) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem xZeroCoordinateOn_restrict (D : ℕ) {V W : (PlaneProj R).Opens} (j : V ⟶ W)
    (hV : V ≤ XZeroOpen R) (hW : W ≤ XZeroOpen R)
    (s : Γ(Twist R (D : ℤ), W)) :
    xZeroCoordinateOn R D hV ((Twist R (D : ℤ)).presheaf.map j.op s) =
      ((PlaneProj R).presheaf.map j.op).hom (xZeroCoordinateOn R D hW s) := by
  refine Subtype.ext (funext (fun (x : V) ↦ HomogeneousLocalization.val_injective _ ?_))
  change ((xZeroCoordinateOn R D hV ((Twist R (D : ℤ)).presheaf.map j.op s)).val x).val =
    ((xZeroCoordinateOn R D hW s).val (j x)).val
  rw [xZeroCoordinateOn_val, xZeroCoordinateOn_val, Proj.twistingSheaf.res_apply]
  have hInv : (xZeroInverseFrameOn R D hV).val x =
      (xZeroInverseFrameOn R D hW).val (j x) := rfl
  exact congrArg (fun t ↦ t * s.val (j x)) hInv

abbrev U := XZeroOpen R
abbrev chartTwist (D : ℕ) := (Twist R (D : ℤ)).restrict (U R).ι
abbrev planeUnit : (PlaneProj R).Modules := SheafOfModules.unit (PlaneProj R).ringCatSheaf
abbrev chartRestrictedUnit := (planeUnit R).restrict (U R).ι
abbrev chartUnit : (U R).toScheme.Modules := SheafOfModules.unit (U R).toScheme.ringCatSheaf

private def coefficientPresheaf (D : ℕ) :
    (chartTwist R D).presheaf ⟶ (chartRestrictedUnit R).presheaf where
  app V := AddCommGrpCat.ofHom (xZeroCoordinateOn R D ((U R).ι_image_le V.unop)).toAddMonoidHom
  naturality V W h := by
    let j : (U R).ι ''ᵁ W.unop ⟶ (U R).ι ''ᵁ V.unop :=
      homOfLE ((U R).ι.image_mono h.unop.le)
    apply ConcreteCategory.hom_ext _ _
    intro s
    change xZeroCoordinateOn R D ((U R).ι_image_le W.unop)
      ((Twist R (D : ℤ)).presheaf.map j.op s) =
        ((PlaneProj R).presheaf.map j.op).hom
          (xZeroCoordinateOn R D ((U R).ι_image_le V.unop) s)
    exact xZeroCoordinateOn_restrict R D j ((U R).ι_image_le W.unop) ((U R).ι_image_le V.unop) s

private def coefficientToRestrictedUnit (D : ℕ) : chartTwist R D ⟶ chartRestrictedUnit R :=
  (SheafOfModules.fullyFaithfulForget _).preimage <|
    PresheafOfModules.homMk (coefficientPresheaf R D) fun V r s ↦ by
      let f := xZeroCoordinateOn R D ((U R).ι_image_le V.unop)
      let b : Γ(PlaneProj R, (U R).ι ''ᵁ V.unop) := (((U R).ι.appIso V.unop).inv).hom r
      let t : Γ(Twist R (D : ℤ), (U R).ι ''ᵁ V.unop) := s
      change f (b • t) = b • f t
      exact f.map_smul b t

def chartCoefficient (D : ℕ) : chartTwist R D ⟶ chartUnit R :=
  coefficientToRestrictedUnit R D ≫ (restrictUnitIso (U R).ι).hom

theorem chartCoefficient_app (D : ℕ) (V : (U R).toScheme.Opens) (s : Γ(chartTwist R D, V)) :
    (chartCoefficient R D).app V s =
      ((U R).ι.appIso V).hom.hom
        (xZeroCoordinateOn R D ((U R).ι_image_le V)
          (((Twist R (D : ℤ)).restrictAppIso (U R).ι V).hom s)) :=
  rfl

theorem chartCoefficient_isIso (D : ℕ) : IsIso (chartCoefficient R D) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro V
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let A := (Twist R (D : ℤ)).restrictAppIso (U R).ι V
  let B := (U R).ι.appIso V
  let c := xZeroCoordinateOn R D ((U R).ι_image_le V)
  have hc : Function.Bijective c :=
    (originalSubopenFrameLinearEquiv R D ((U R).ι_image_le V)).symm.bijective
  let F : Γ(chartTwist R D, V) → Γ((U R).toScheme, V) := fun s ↦ (chartCoefficient R D).app V s
  change Function.Bijective F
  rw [show F = (fun s ↦ B.hom.hom (c (A.hom s))) from funext (chartCoefficient_app R D V)]
  exact B.commRingCatIsoToRingEquiv.bijective.comp (hc.comp (ConcreteCategory.bijective_of_isIso A.hom))

def chartFrameIso (D : ℕ) : chartTwist R D ≅ chartUnit R :=
  let _ : IsIso (chartCoefficient R D) := chartCoefficient_isIso R D
  asIso (chartCoefficient R D)

def chartFrameTop (D : ℕ) : Γ(chartTwist R D, (⊤ : (U R).toScheme.Opens)) :=
  ((Twist R (D : ℤ)).restrictAppIso (U R).ι ⊤).inv (xZeroFrameOn R D ((U R).ι ''ᵁ ⊤))

theorem chartCoefficient_top_frame (D : ℕ) :
    (chartCoefficient R D).app (⊤ : (U R).toScheme.Opens) (chartFrameTop R D) =
      (1 : Γ((U R).toScheme, (⊤ : (U R).toScheme.Opens))) := by
  let V : (U R).toScheme.Opens := ⊤
  let E := (Twist R (D : ℤ)).restrictAppIso (U R).ι V
  let s := xZeroFrameOn R D ((U R).ι ''ᵁ V)
  have he : E.hom (chartFrameTop R D) = s := by
    change E.hom (E.inv s) = s
    exact ConcreteCategory.congr_hom E.inv_hom_id s
  exact (chartCoefficient_app R D V (chartFrameTop R D)).trans
    ((congrArg (fun z : Γ(Twist R (D : ℤ), (U R).ι ''ᵁ V) ↦
      ((U R).ι.appIso V).hom.hom (xZeroCoordinateOn R D ((U R).ι_image_le V) z)) he).trans
      ((congrArg ((U R).ι.appIso V).hom.hom (xZeroCoordinateOn_frame R D ((U R).ι_image_le V))).trans
        (map_one ((U R).ι.appIso V).hom.hom)))

end
end EPIPaperI.CriticalProperRelativeTwistFrameModule
