import EPIActualNativeGlobalRegularPrincipalIdealIso
import EPIPaperICentreParameter
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic

/-! The parameter ideal of a flat family has a canonical global frame -/
namespace EPI.Incidence.Coble.TwoWeights.BridgeComparison
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}}
open EPI.ActualNativeGlobalRegularPrincipalIdealIso
theorem time_frame {K : Type u} [Field K]
    (π : X ⟶ Spec (.of (PowerSeries K))) [Flat π] :
    let F := (Hypersurface.principal (PowerSeries.X : PowerSeries K)).comap π
    F.IsEffectiveCartier ∧ Nonempty (𝟙_ X.Modules ≅ F.sheaf) := by
  let s := π.appTop ((Scheme.ΓSpecIso (.of (PowerSeries K))).inv PowerSeries.X)
  let F := (Hypersurface.principal (PowerSeries.X : PowerSeries K)).comap π
  have e : F = ofIdealTop (Ideal.span {s}) := by
    unfold F
    rw [Hypersurface.principal,BlowCenter.sheaf,comap_ofIdealTop,
      Ideal.map_span,Set.image_singleton,Ideal.map_span,Set.image_singleton]
  have c : F.IsEffectiveCartier := by
    rw [e]
    exact π.isEffectiveCartier_ofIdealTop_span_appTop
      (Scheme.isSMulRegular_ΓSpecIso_inv (fun _ _ h => mul_left_cancel₀ PowerSeries.X_ne_zero h))
  have gen (U : X.affineOpens) :
      F.ideal U = Ideal.span {X.presheaf.map U.val.leTop.op s} := by
    rw [e,ofIdealTop_ideal,Ideal.map_span,Set.image_singleton]
    rfl
  have reg (U : X.Opens) : IsRegular (X.presheaf.map U.leTop.op s) := by
    have r := Scheme.isSMulRegular_map_of_forall_affineOpens (show U ≤ ⊤ from le_top)
      (fun W _ => c.isSMulRegular_of_ideal_eq_span_singleton (gen W))
    exact (Commute.isRegular_iff (fun z => mul_comm _ z)).mpr r
  obtain ⟨q,_⟩ := exists_actual_native_regular_global_principal_ideal_iso F s reg gen
  exact ⟨c,⟨q⟩⟩

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
