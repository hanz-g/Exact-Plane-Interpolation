import BiranIIOriginalTauLocalizedMarkedKernel
import BiranIIOriginalMarkedClosedTauKernel

/-! Transport of the actual localized marked section ideals through
the localization of the original quotient map. -/
namespace BiranII.OriginalTauLocalizedMarkTransport

open scoped BigOperators
open BiranII.OriginalMarkedCentralTauOpen BiranII.OriginalMarkedClosedTauKernel
open BiranII.OriginalTauLocalizedMarkedKernel

set_option autoImplicit false

noncomputable section
universe u v
variable {R : Type u} [CommRing R] [IsDomain R] (τ : R) (hτ : τ ≠ 0) (D : R)

local notation "A" => firstDNCActualTauChart τ hτ
local notation "A₀" => tauClosedRing τ hτ
local notation "L" => actualTauLocalizedRing τ hτ D
local notation "L₀" => actualClosedTauLocalizedRing τ hτ D
local notation "k" => Ideal.Quotient.mk (tauParameterCut τ hτ)
local notation "kD" => actualLocalizedTauPhysicalCut τ hτ D

omit [IsDomain R] in
theorem actual_localized_tau_cut_comp :
    (kD).comp (algebraMap A L) = (algebraMap A₀ L₀).comp k :=
  RingHom.ext (actual_localized_tau_physical_cut_on_base τ hτ D)

theorem actual_localized_tau_mark_kernel_map_cut (q : Fin 2 → R) :
    (RingHom.ker (actualLocalizedTauMarkEval τ hτ D q)).map kD =
      RingHom.ker (actualLocalizedClosedTauMarkEval τ hτ D q) := by
  rw [actual_localized_tau_mark_kernel, actual_localized_closed_tau_mark_kernel,
    actual_closed_tau_mark_kernel_is_map]
  simp only [Ideal.map_map]
  exact congrArg (fun f : A →+* L₀ => (RingHom.ker (firstDNCMarkedTauChartEval τ hτ q)).map f)
    (actual_localized_tau_cut_comp τ hτ D)

theorem actual_localized_tau_mark_product_map_cut {ι : Type v} (s : Finset ι)
    (q : ι → Fin 2 → R) :
    (∏ i ∈ s, RingHom.ker (actualLocalizedTauMarkEval τ hτ D (q i))).map kD =
      ∏ i ∈ s, RingHom.ker (actualLocalizedClosedTauMarkEval τ hτ D (q i)) := by
  calc
    _ = ∏ i ∈ s, (RingHom.ker (actualLocalizedTauMarkEval τ hτ D (q i))).map kD :=
      map_prod (Ideal.mapHom kD) (fun i => RingHom.ker (actualLocalizedTauMarkEval τ hτ D (q i))) s
    _ = _ := Finset.prod_congr rfl (fun i _ => actual_localized_tau_mark_kernel_map_cut τ hτ D (q i))

end
end BiranII.OriginalTauLocalizedMarkTransport
