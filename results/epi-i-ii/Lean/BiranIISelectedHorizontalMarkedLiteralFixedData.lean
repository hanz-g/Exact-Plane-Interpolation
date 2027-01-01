import BiranIISelectedHorizontalMarkedLiteralEndpoint

/-! Independent rigid terminal derivation for one original selected
native horizontal marked chart: one fixed bSel/jSel/lSel/x witness,
actual same ideal powers on its base, actual two open lifts and
true Rees twisting module. The gigantic original telescope is absent. -/
namespace BiranII.SelectedHorizontalMarkedLiteralEndpoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.IdealSheafData reesAlgebra
open BiranII.NativeHorizontalPowerFromBase BiranII.NativeHorizontalOpenIdealTwist
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_horizontal_marked_endpoint_of_fixed_data
    {X' Vbase JG Eₛ Bₛ : Scheme.{u}} {T : Type u} [CommRing T]
    (bV : JG ⟶ Vbase) (eₛ : Eₛ ⟶ Vbase) (bₛ : Bₛ ⟶ JG) [IsOpenImmersion bₛ]
    (eV : Vbase ⟶ X') (U : X'.Opens)
    (Dv : Vbase.IdealSheafData) (Jh : JG.IdealSheafData)
    (Ksel : Eₛ.IdealSheafData) (JT : Ideal T) (n : ℕ)
    (bSel : Bₛ ⟶ Eₛ) (jSel : Spec (CommRingCat.of T) ⟶ Eₛ)
    (ℓSel : Proj (grade JT) ⟶ Bₛ) (x : Fin 2 → T)
    (hB : IsPullback bₛ bSel bV eₛ)
    (hRange : Set.range jSel = (eₛ ⁻¹ᵁ (eV ⁻¹ᵁ U) : Set ↥Eₛ))
    (hChart : IsPullback (Proj.toSpecCoeff (grade JT)) ℓSel jSel bSel)
    (hj : IsOpenImmersion jSel) (hl : IsOpenImmersion ℓSel)
    (hId : (Dv.comap eₛ).comap jSel = ofIdealTop (JT.map (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom))
    (hK : Ksel.comap jSel = ofIdealTop ((JT ^ n).map (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom))
    (hH : Jh.comap bₛ = Ksel.comap bSel)
    (hMem : ∀ j, x j ∈ JT) (hSpan : Ideal.span (Set.range x) = JT)
    (hPair : Ideal.span ({x 0,x 1} : Set T) = JT) :
    NativeSelectedHorizontalMarkedEndpoint bV eₛ bₛ eV U Dv Jh JT n := by
  let _ : IsOpenImmersion ℓSel := hl
  have hIdeal := actual_native_horizontal_power_from_same_base_chart JT n bSel
    (Jh.comap bₛ) Ksel jSel ℓSel hChart hH hK
  have eH := actual_native_horizontal_twist_of_open_ideal JT n Jh bₛ ℓSel hIdeal x hMem hSpan
  exact ⟨bSel,jSel,ℓSel,x,hB,hRange,hChart,hj,hl,hId,hMem,hSpan,hPair,eH⟩

end
end BiranII.SelectedHorizontalMarkedLiteralEndpoint
