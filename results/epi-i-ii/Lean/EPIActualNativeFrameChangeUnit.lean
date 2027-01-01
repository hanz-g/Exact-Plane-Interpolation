import EPIActualNativeFramedCoefficientTransition

/-! Any two genuine native unit frames of the same actual module
differ by a unit in the actual scheme's structure section ring.
No choice of an external trivializing coordinate is introduced. -/
noncomputable section
namespace EPI.ActualOpenDualFrame
open AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem unit_scalar_value_for_transition {X : Scheme.{u}} (r : Γ(X,⊤)) :
    (O X).unitHomEquivTop ((O X).globalSectionsSmul r) = r := by
  change ((O X).globalSectionsSmul r).app (⊤ : X.Opens) (1 : Γ(X,⊤)) = r
  exact (globalSectionsSmul_app_top_apply (O X) r (1 : Γ(X,⊤))).trans (mul_one r)

theorem actual_native_frame_change_is_unit
    {X : Scheme.{u}} {M : X.Modules} (e₀ e₁ : O X ≅ M) :
    ∃ u : (Γ(X,⊤))ˣ,
      e₁.hom = (O X).globalSectionsSmul (↑u : Γ(X,⊤)) ≫ e₀.hom := by
  let r : Γ(X,⊤) := (O X).unitHomEquivTop (e₁.hom ≫ e₀.inv)
  let s : Γ(X,⊤) := (O X).unitHomEquivTop (e₀.hom ≫ e₁.inv)
  have hr : (O X).globalSectionsSmul r = e₁.hom ≫ e₀.inv :=
    (O X).unitHomEquivTop.injective (unit_scalar_value_for_transition r)
  have hs : (O X).globalSectionsSmul s = e₀.hom ≫ e₁.inv :=
    (O X).unitHomEquivTop.injective (unit_scalar_value_for_transition s)
  have h : (O X).globalSectionsSmul (s*r) = (O X).globalSectionsSmul (1 : Γ(X,⊤)) := by
    rw [globalSectionsSmul_mul,hr,hs,globalSectionsSmul_one]
    simp only [Category.assoc,Iso.inv_hom_id_assoc,Iso.hom_inv_id]
  have hs' : s*r = 1 := (unit_scalar_value_for_transition (s*r)).symm.trans
    ((congrArg (O X).unitHomEquivTop h).trans (unit_scalar_value_for_transition 1))
  let u : (Γ(X,⊤))ˣ := ⟨r,s,(mul_comm r s).trans hs',hs'⟩
  refine ⟨u,?_⟩
  change e₁.hom = (O X).globalSectionsSmul r ≫ e₀.hom
  rw [hr]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

end EPI.ActualOpenDualFrame
