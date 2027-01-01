import BiranIINativeSelectedHorizontalMarkedTransport

/-! Exact rigid adapter from the independently checked single actual
marked endpoint to the fixed projection's rigid chart data. The full
original geometry telescope and the family of selected rings are absent. -/
namespace BiranII.NativeSelectedHorizontalMarkedEndpointTransport
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry reesAlgebra
open Scheme.IdealSheafData
open BiranII.NativeSelectedHorizontalMarkedTransport
open BiranII.SelectedHorizontalMarkedLiteralEndpoint
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_transport_marked_endpoint
    {X' Vbase JG Eₛ Bₛ : Scheme.{u}} {T : Type u} [CommRing T]
    (bV : JG ⟶ Vbase) (eₛ : Eₛ ⟶ Vbase) [Mono eₛ] (bₛ : Bₛ ⟶ JG)
    (eV : Vbase ⟶ X') (U : X'.Opens)
    (Dv : Vbase.IdealSheafData) (Jh : JG.IdealSheafData) (JT : Ideal T) (n : ℕ)
    (p : Bₛ ⟶ Eₛ) (HP : IsPullback bₛ p bV eₛ)
    (h : NativeSelectedHorizontalMarkedEndpoint bV eₛ bₛ eV U Dv Jh JT n) :
    NativeSelectedHorizontalMarkedChart p (CommRingCat.of T) JT (eₛ ⁻¹ᵁ (eV ⁻¹ᵁ U))
      (Dv.comap eₛ) ((Scheme.Modules.pullback bₛ).obj Jh.sheaf) n :=
  actual_native_transport_marked_chart_same_projection eₛ bₛ bV p HP (CommRingCat.of T)
    JT (eₛ ⁻¹ᵁ (eV ⁻¹ᵁ U)) (Dv.comap eₛ) ((Scheme.Modules.pullback bₛ).obj Jh.sheaf) n h

end
end BiranII.NativeSelectedHorizontalMarkedEndpointTransport
