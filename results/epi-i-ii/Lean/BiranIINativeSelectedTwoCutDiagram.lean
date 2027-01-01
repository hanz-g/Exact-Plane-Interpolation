import BiranIINativeBaseWeightedIdealTwoCuts
import BiranIINativeHorizontalIdealTwoCuts

/-! Fixed actual two-cut diagram, deliberately independent of any
weighted H/K argument. Its source schemes, base schemes, ring maps,
original chart arrows and selected center ideal are parameters. -/
namespace BiranII.NativeSelectedTwoCutDiagram
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open Scheme.IdealSheafData BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.NativeBaseWeightedIdealTwoCuts BiranII.NativeHorizontalIdealTwoCuts
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

structure CutDiagram
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (J : Ideal A)
    {X₀ X₁ X₂ Y₀ Y₁ Y₂ : Scheme.{u}}
    (j : Proj (grade J) ⟶ X₀) (inc : Spec (CommRingCat.of A) ⟶ Y₀)
    (b₀ : X₁ ⟶ X₀) (b₁ : X₂ ⟶ X₁)
    (e₀ : Y₁ ⟶ Y₀) (e₁ : Y₂ ⟶ Y₁) (p₀ : X₁ ⟶ Y₁)
    (W : Y₂.Opens) (D : Y₂.IdealSheafData) where
  p : X₂ ⟶ Y₂
  u : Spec (CommRingCat.of C) ⟶ Y₂
  l : Proj (grade ((J.map f).map g)) ⟶ X₂
  l₀ : Proj (grade (J.map f)) ⟶ X₁
  q₀ : Proj (grade (J.map f)) ⟶ Proj (grade J)
  q₁ : Proj (grade ((J.map f).map g)) ⟶ Proj (grade (J.map f))
  baseCart : IsPullback b₁ p p₀ e₁
  range_u : Set.range u = (W : Set ↥Y₂)
  chart : IsPullback (Proj.toSpecCoeff (grade ((J.map f).map g))) l u p
  open_u : IsOpenImmersion u
  open_l : IsOpenImmersion l
  center : D.comap u = ofIdealTop (((J.map f).map g).map (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom)
  baseRead : u ≫ e₁ ≫ e₀ = Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) ≫ inc
  cut₀ : l₀ ≫ b₀ = q₀ ≫ j
  cut₁ : l ≫ b₁ = q₁ ≫ l₀
  coeff₀ : q₀ ≫ Proj.toSpecCoeff (grade J) =
    Proj.toSpecCoeff (grade (J.map f)) ≫ Spec.map (CommRingCat.ofHom f)
  coeff₁ : q₁ ≫ Proj.toSpecCoeff (grade (J.map f)) =
    Proj.toSpecCoeff (grade ((J.map f).map g)) ≫ Spec.map (CommRingCat.ofHom g)

theorem actual_native_two_cut_readback_of_weighted_diagram
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (J : Ideal A)
    {X₀ X₁ X₂ Y₀ Y₁ Y₂ : Scheme.{u}}
    (j : Proj (grade J) ⟶ X₀) (inc : Spec (CommRingCat.of A) ⟶ Y₀)
    (b₀ : X₁ ⟶ X₀) (b₁ : X₂ ⟶ X₁)
    (e₀ : Y₁ ⟶ Y₀) (e₁ : Y₂ ⟶ Y₁) (p₀ : X₁ ⟶ Y₁)
    (W : Y₂.Opens) (D : Y₂.IdealSheafData)
    (P : CutDiagram f g J j inc b₀ b₁ e₀ e₁ p₀ W D)
    (H : X₀.IdealSheafData) (K : Y₀.IdealSheafData) (n : ℕ)
    (hH : H.comap j = firstNativeExceptionalIdealSheaf J ^ n)
    (hK : K.comap inc = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker ^ n) :
    ((H.comap b₀).comap b₁).comap P.l = firstNativeExceptionalIdealSheaf ((J.map f).map g) ^ n ∧
    ((K.comap e₀).comap e₁).comap P.u =
      ofIdealTop ((((J.map f).map g)^n).map (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom) :=
  ⟨actual_native_horizontal_ideal_on_two_cut_lifts f g J n
    H j b₀ b₁ P.l₀ P.l P.q₀ P.q₁ P.cut₀ P.cut₁ P.coeff₀ P.coeff₁ hH,
    actual_native_base_weighted_ideal_two_cut_affine f g J n K inc e₀ e₁ P.u P.baseRead hK⟩

end
end BiranII.NativeSelectedTwoCutDiagram
