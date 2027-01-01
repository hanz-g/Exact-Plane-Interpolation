import EPIActualOverSiteDirectSubopenFrame

/-! Native over-site edge changes become direct subopen changes, with
literal signed horizontal powers. No original-family reduction involved. -/
noncomputable section
namespace EPI.ActualNativeLaurentChartReadback
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem direct_native_frame_transition_of_over_site
    {X : Scheme.{u}} (M : X.Modules) {U V₀ V₁ : X.Opens} (h₀ : U ≤ V₀) (h₁ : U ≤ V₁)
    (e₀ : O V₀.toScheme ≅ M.restrict V₀.ι) (e₁ : O V₁.toScheme ≅ M.restrict V₁.ι)
    (r : Γ(U.toScheme,⊤))
    (h : (restrictNativeFrame M (homOfLE h₁) e₁).hom =
      (O U.toScheme).globalSectionsSmul r ≫ (restrictNativeFrame M (homOfLE h₀) e₀).hom) :
    (nativeDirectSubopenFrame h₁ M e₁).hom =
      (O U.toScheme).globalSectionsSmul r ≫ (nativeDirectSubopenFrame h₀ M e₀).hom := by
  rw [← over_site_and_direct_native_subopen_frame_eq h₀ M e₀,
    ← over_site_and_direct_native_subopen_frame_eq h₁ M e₁]
  exact h

theorem target_horizontal_power_readback {R : Type u} [CommRing R] (y : Rˣ) (d q : ℕ) :
    (↑(y^(6*(d : ℤ)-38*(q : ℤ))) : R) =
      (↑(y^(2*(q : ℤ))) : R) * ((↑(y^(-(40*(q : ℤ)))) : R) * (↑(y^(6*(d : ℤ))) : R)) := by
  have he : 6*(d : ℤ)-38*(q : ℤ) = 2*(q : ℤ)+(-(40*(q : ℤ))+6*(d : ℤ)) := by ring
  rw [he,zpow_add,zpow_add,Units.val_mul,Units.val_mul]

end EPI.ActualNativeLaurentChartReadback
