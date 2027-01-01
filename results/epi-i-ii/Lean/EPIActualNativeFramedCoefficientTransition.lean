import EPIActualNativeHomScalar
import TauCeti.AlgebraicGeometry.Modules.Sections

/-! Change of the two native line frames on the same actual overlap.
The coefficient identity is cross-multiplied, so it also gives the
literal Laurent frame transformation once the true scalar units are read. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualNativeFramedCoefficientTransition
universe u
variable {X : Scheme.{u}}

private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem unit_scalar_value (r : Γ(X,⊤)) :
    (O X).unitHomEquivTop ((O X).globalSectionsSmul r) = r := by
  change ((O X).globalSectionsSmul r).app (⊤ : X.Opens) (1 : Γ(X,⊤)) = r
  exact (globalSectionsSmul_app_top_apply (O X) r (1 : Γ(X,⊤))).trans (mul_one r)

theorem coefficient_comp_target_frame {A B : X.Modules} (m : A ⟶ B)
    (a : O X ≅ A) (b : O X ≅ B) :
    a.hom ≫ m =
      (O X).globalSectionsSmul ((O X).unitHomEquivTop (a.hom ≫ m ≫ b.inv)) ≫ b.hom := by
  have h : (O X).globalSectionsSmul ((O X).unitHomEquivTop (a.hom ≫ m ≫ b.inv)) =
      a.hom ≫ m ≫ b.inv :=
    (O X).unitHomEquivTop.injective (unit_scalar_value _)
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem actual_frame_coefficient_cross_multiply {A B : X.Modules} (m : A ⟶ B)
    (a₀ a₁ : O X ≅ A) (b₀ b₁ : O X ≅ B) (u v c₀ c₁ : Γ(X,⊤))
    (hA : a₁.hom = (O X).globalSectionsSmul u ≫ a₀.hom)
    (hB : b₁.hom = (O X).globalSectionsSmul v ≫ b₀.hom)
    (h₀ : a₀.hom ≫ m = (O X).globalSectionsSmul c₀ ≫ b₀.hom)
    (h₁ : a₁.hom ≫ m = (O X).globalSectionsSmul c₁ ≫ b₁.hom) :
    c₀ * u = v * c₁ := by
  have hl : (O X).globalSectionsSmul (c₀*u) ≫ b₀.hom = a₁.hom ≫ m := by
    rw [globalSectionsSmul_mul, Category.assoc, ← h₀, ← Category.assoc, ← hA]
  have hr : (O X).globalSectionsSmul (v*c₁) ≫ b₀.hom = a₁.hom ≫ m := by
    rw [globalSectionsSmul_mul, Category.assoc, ← hB, ← h₁]
  have he := (cancel_mono b₀.hom).mp (hl.trans hr.symm)
  exact (unit_scalar_value (c₀*u)).symm.trans
    ((congrArg (O X).unitHomEquivTop he).trans (unit_scalar_value (v*c₁)))

end EPI.ActualNativeFramedCoefficientTransition
