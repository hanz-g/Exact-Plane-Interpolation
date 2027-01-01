import BiranIINativeExceptionalIdealCoefficientMap

/-! True exceptional ideal inclusion after the actual τ cut and the
actual selected scalar extension, both with exact coefficient projection
and same original chart lift. No flatness of the τ cut is assumed. -/
namespace BiranII.NativeHorizontalIdealTwoCuts
open AlgebraicGeometry CategoryTheory reesAlgebra
open Scheme.IdealSheafData BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.NativeExceptionalIdealCoefficientMap
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_horizontal_ideal_on_two_cut_lifts
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (J : Ideal A) (n : ℕ)
    {X Y Z : Scheme.{u}} (H : X.IdealSheafData)
    (j : Proj (grade J) ⟶ X) (b₀ : Y ⟶ X) (b : Z ⟶ Y)
    (l₀ : Proj (grade (J.map f)) ⟶ Y)
    (l : Proj (grade ((J.map f).map g)) ⟶ Z)
    (g₀ : Proj (grade (J.map f)) ⟶ Proj (grade J))
    (g₁ : Proj (grade ((J.map f).map g)) ⟶ Proj (grade (J.map f)))
    (h₀ : l₀ ≫ b₀ = g₀ ≫ j) (h₁ : l ≫ b = g₁ ≫ l₀)
    (hC₀ : g₀ ≫ Proj.toSpecCoeff (grade J) =
      Proj.toSpecCoeff (grade (J.map f)) ≫ Spec.map (CommRingCat.ofHom f))
    (hC₁ : g₁ ≫ Proj.toSpecCoeff (grade (J.map f)) =
      Proj.toSpecCoeff (grade ((J.map f).map g)) ≫ Spec.map (CommRingCat.ofHom g))
    (hH : H.comap j = firstNativeExceptionalIdealSheaf J ^ n) :
    ((H.comap b₀).comap b).comap l = firstNativeExceptionalIdealSheaf ((J.map f).map g) ^ n := by
  have hI₀ : (H.comap b₀).comap l₀ = firstNativeExceptionalIdealSheaf (J.map f) ^ n := by
    rw [← comap_comp,h₀,comap_comp,hH]
    exact actual_native_exceptional_ideal_coefficient_map f J g₀ hC₀ n
  rw [← comap_comp,h₁,comap_comp,hI₀]
  exact actual_native_exceptional_ideal_coefficient_map g (J.map f) g₁ hC₁ n
end
end BiranII.NativeHorizontalIdealTwoCuts
