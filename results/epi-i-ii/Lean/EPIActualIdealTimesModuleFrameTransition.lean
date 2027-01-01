import EPIActualPullbackFrameScalar
import EPISchemeActualIdealTimesModule
import TauCeti.AlgebraicGeometry.Modules.Sections

/-! Compute changes of basis in a genuine ideal-times-module before
restriction to a divisor. The result is a morphism equality, so it can
then be pulled back; injectivity of the pulled inclusion is not used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.SchemeActualIdealTimesModule
open scoped AlgebraicGeometry

namespace EPI.ActualIdealTimesModuleFrameTransition
universe u

private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem cancel_unit_hom_of_injective_sections {X : Scheme.{u}}
    {P M : X.Modules} (j : P ⟶ M)
    (hj : Function.Injective (Scheme.Modules.Hom.app j (⊤ : X.Opens)))
    {f g : O X ⟶ P} (h : f ≫ j = g ≫ j) : f = g := by
  apply P.unitHomEquivTop.injective
  apply hj
  exact (unitHomEquivTop_comp P f j).symm.trans
    ((congrArg M.unitHomEquivTop h).trans (unitHomEquivTop_comp P g j))

/-- On the overlap, a change of included coefficient by u and of
ambient frame by v changes the genuine product frame by u*v. -/
theorem included_product_frame_transition {X : Scheme.{u}} {P M : X.Modules}
    (j : P ⟶ M) (hj : Function.Injective (Scheme.Modules.Hom.app j (⊤ : X.Opens)))
    (p₀ p₁ : O X ≅ P) (m₀ m₁ : O X ≅ M) (a₀ a₁ u v : Γ(X,⊤))
    (h₀ : p₀.hom ≫ j = (O X).globalSectionsSmul a₀ ≫ m₀.hom)
    (h₁ : p₁.hom ≫ j = (O X).globalSectionsSmul a₁ ≫ m₁.hom)
    (ha : a₁ = u*a₀)
    (hm : m₁.hom = (O X).globalSectionsSmul v ≫ m₀.hom) :
    p₁.hom = (O X).globalSectionsSmul (u*v) ≫ p₀.hom := by
  apply cancel_unit_hom_of_injective_sections j hj
  have hL : p₁.hom ≫ j = (O X).globalSectionsSmul (a₁*v) ≫ m₀.hom := by
    rw [h₁,hm,← Category.assoc,← globalSectionsSmul_mul,mul_comm v a₁]
  have hR : ((O X).globalSectionsSmul (u*v) ≫ p₀.hom) ≫ j =
      (O X).globalSectionsSmul (a₁*v) ≫ m₀.hom := by
    rw [Category.assoc,h₀,← Category.assoc,← globalSectionsSmul_mul]
    exact congrArg (fun r : Γ(X,⊤) => (O X).globalSectionsSmul r ≫ m₀.hom)
      ((show a₀ * (u*v) = (u*a₀)*v by ac_rfl).trans (congrArg (fun z : Γ(X,⊤) => z*v) ha.symm))
  exact hL.trans hR.symm

private theorem restricted_product_inclusion_app_injective {X : Scheme.{u}}
    (I : X.IdealSheafData) (M : X.Modules) (U : X.Opens) :
    Function.Injective (Scheme.Modules.Hom.app ((restrictFunctor U.ι).map (inclusion I M))
      (⊤ : U.toScheme.Opens)) := by
  let P : X.Modules := (idealTimesModule I M).toSheafOfModules
  let f := U.ι
  let V : U.toScheme.Opens := ⊤
  let j : P ⟶ M := inclusion I M
  let E := P.restrictAppIso f V
  let D := M.restrictAppIso f V
  let J := (restrictFunctor f).map j
  have h : J.app V ≫ D.hom = E.hom ≫ j.app (f ''ᵁ V) := rfl
  intro x y he
  apply (ConcreteCategory.bijective_of_isIso E.hom).1
  apply inclusion_app_injective I M (f ''ᵁ V)
  exact (ConcreteCategory.congr_hom h x).symm.trans
    ((congrArg D.hom he).trans (ConcreteCategory.congr_hom h y))

/-- Apply the included frame calculation on an actual open of the
actual ideal-times-module, with its own canonical inclusion. -/
theorem actual_product_restricted_frame_transition {X : Scheme.{u}}
    (I : X.IdealSheafData) (M : X.Modules) (U : X.Opens)
    (p₀ p₁ : O U.toScheme ≅
      ((show X.Modules from (idealTimesModule I M).toSheafOfModules).restrict U.ι))
    (m₀ m₁ : O U.toScheme ≅ M.restrict U.ι) (a₀ a₁ u v : Γ(U.toScheme,⊤))
    (h₀ : p₀.hom ≫ (restrictFunctor U.ι).map (inclusion I M) =
      (O U.toScheme).globalSectionsSmul a₀ ≫ m₀.hom)
    (h₁ : p₁.hom ≫ (restrictFunctor U.ι).map (inclusion I M) =
      (O U.toScheme).globalSectionsSmul a₁ ≫ m₁.hom)
    (ha : a₁ = u*a₀)
    (hm : m₁.hom = (O U.toScheme).globalSectionsSmul v ≫ m₀.hom) :
    p₁.hom = (O U.toScheme).globalSectionsSmul (u*v) ≫ p₀.hom :=
  included_product_frame_transition ((restrictFunctor U.ι).map (inclusion I M))
    (restricted_product_inclusion_app_injective I M U) p₀ p₁ m₀ m₁ a₀ a₁ u v h₀ h₁ ha hm

/-- Transport the already proved change of actual frames to a closed
or open inverse image. This never cancels a pulled-back inclusion. -/
theorem actual_pulled_frame_transition {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    (M : Y.Modules) (e₀ e₁ : O U.toScheme ≅ M.restrict U.ι) (r : Γ(U.toScheme,⊤))
    (h : e₁.hom = (O U.toScheme).globalSectionsSmul r ≫ e₀.hom) :
    (EPI.ActualPullbackOpenFrame.pullbackOpenFrame f U M e₁).hom =
      (O (f ⁻¹ᵁ U).toScheme).globalSectionsSmul ((morphismRestrict f U).appTop r) ≫
        (EPI.ActualPullbackOpenFrame.pullbackOpenFrame f U M e₀).hom := by
  have h' : e₁.hom ≫ (restrictFunctor U.ι).map (𝟙 M) =
      (O U.toScheme).globalSectionsSmul r ≫ e₀.hom := by
    rw [(restrictFunctor U.ι).map_id M,Category.comp_id,h]
  have H := EPI.ActualPullbackOpenFrame.pullbackOpenFrame_scalar_square f U (𝟙 M) e₁ e₀ r h'
  rw [(pullback f).map_id M,
    (restrictFunctor (f ⁻¹ᵁ U).ι).map_id ((pullback f).obj M),Category.comp_id] at H
  exact H

end EPI.ActualIdealTimesModuleFrameTransition
