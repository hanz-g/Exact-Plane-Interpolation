import BiranIIOriginalSecondSelectedVerticalHorizontalMarkedChart

/-! The exact terminal output of the original selected horizontal
marked chart, with the literal native U,E,B,J and same two cut
projection arrows exposed as typed arguments. No existential witness
is split from any other field. -/
namespace BiranII.SelectedHorizontalMarkedLiteralEndpoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.IdealSheafData reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def NativeSelectedHorizontalMarkedEndpoint
    {X' Vbase JG Eₛ Bₛ : Scheme.{u}} {T : Type u} [CommRing T]
    (bV : JG ⟶ Vbase) (eₛ : Eₛ ⟶ Vbase) (bₛ : Bₛ ⟶ JG)
    (eV : Vbase ⟶ X') (U : X'.Opens)
    (Dv : Vbase.IdealSheafData) (Jh : JG.IdealSheafData) (JT : Ideal T) (weight : ℕ) : Prop :=
  ∃ (bSel : Bₛ ⟶ Eₛ) (jSel : Spec (CommRingCat.of T) ⟶ Eₛ)
    (ℓSel : Proj (grade JT) ⟶ Bₛ) (x : Fin 2 → T),
    IsPullback bₛ bSel bV eₛ ∧
    Set.range jSel = (eₛ ⁻¹ᵁ (eV ⁻¹ᵁ U) : Set ↥Eₛ) ∧
    IsPullback (Proj.toSpecCoeff (grade JT)) ℓSel jSel bSel ∧
    IsOpenImmersion jSel ∧ IsOpenImmersion ℓSel ∧
    (Dv.comap eₛ).comap jSel = ofIdealTop (JT.map (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom) ∧
    (∀ j, x j ∈ JT) ∧ Ideal.span (Set.range x) = JT ∧
    Ideal.span ({x 0,x 1} : Set T) = JT ∧
    Nonempty ((Scheme.Modules.pullback ℓSel).obj
      ((Scheme.Modules.pullback bₛ).obj Jh.sheaf) ≅
      Proj.twistingSheaf (grade JT) (weight : ℤ))

theorem literal_native_selected_horizontal_marked_endpoint
    {X' Vbase JG Eₛ Bₛ : Scheme.{u}} {T : Type u} [CommRing T]
    (bV : JG ⟶ Vbase) (eₛ : Eₛ ⟶ Vbase) (bₛ : Bₛ ⟶ JG)
    (eV : Vbase ⟶ X') (U : X'.Opens)
    (Dv : Vbase.IdealSheafData) (Jh : JG.IdealSheafData) (JT : Ideal T) (weight : ℕ) :
    NativeSelectedHorizontalMarkedEndpoint bV eₛ bₛ eV U Dv Jh JT weight ↔
      ∃ (bSel : Bₛ ⟶ Eₛ) (jSel : Spec (CommRingCat.of T) ⟶ Eₛ)
        (ℓSel : Proj (grade JT) ⟶ Bₛ) (x : Fin 2 → T),
        IsPullback bₛ bSel bV eₛ ∧
        Set.range jSel = (eₛ ⁻¹ᵁ (eV ⁻¹ᵁ U) : Set ↥Eₛ) ∧
        IsPullback (Proj.toSpecCoeff (grade JT)) ℓSel jSel bSel ∧
        IsOpenImmersion jSel ∧ IsOpenImmersion ℓSel ∧
        (Dv.comap eₛ).comap jSel = ofIdealTop (JT.map (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom) ∧
        (∀ j, x j ∈ JT) ∧ Ideal.span (Set.range x) = JT ∧
        Ideal.span ({x 0,x 1} : Set T) = JT ∧
        Nonempty ((Scheme.Modules.pullback ℓSel).obj
          ((Scheme.Modules.pullback bₛ).obj Jh.sheaf) ≅
          Proj.twistingSheaf (grade JT) (weight : ℤ)) :=
  Iff.rfl

end
end BiranII.SelectedHorizontalMarkedLiteralEndpoint
