import BiranIIOriginalMarkedCentralTauOpen
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The particular original marked specialization is a closed immersion
into the physical closed τ-chart. This identifies the actual affine point
map, not the global named attaching line. -/
namespace BiranII.OriginalMarkedClosedTauImmersion
open AlgebraicGeometry MvPolynomial
open BiranII.OriginalMarkedCentralTauOpen

set_option autoImplicit false

noncomputable section
universe u
variable {R : Type u} [CommRing R] [IsDomain R] (τ : R) (hτ : τ ≠ 0) (q : Fin 2 → R)

theorem actual_closed_tau_mark_eval_coeff (r : R) :
    tauMarkedClosedEval τ hτ q
        (Ideal.Quotient.mk (tauParameterCut τ hτ)
          (algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) (C r))) =
      Ideal.Quotient.mk (Ideal.span ({τ} : Set R)) r := by
  change ((tauMarkedClosedEval τ hτ q).comp (Ideal.Quotient.mk (tauParameterCut τ hτ)))
    (algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) (C r)) = _
  rw [tau_marked_closed_eval_comp_mk]
  exact congrArg (Ideal.Quotient.mk (Ideal.span ({τ} : Set R)))
    (firstDNCMarkedTauChartEval_coeff τ hτ q r)

theorem actual_closed_tau_mark_eval_surjective :
    Function.Surjective (tauMarkedClosedEval τ hτ q) := by
  have hs : Function.Surjective (Ideal.Quotient.mk (Ideal.span ({τ} : Set R))) :=
    Ideal.Quotient.mk_surjective
  intro a
  obtain ⟨r, rfl⟩ := hs a
  exact ⟨Ideal.Quotient.mk (tauParameterCut τ hτ)
    (algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) (C r)),
      actual_closed_tau_mark_eval_coeff τ hτ q r⟩

theorem actual_closed_tau_mark_isClosedImmersion :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (tauMarkedClosedEval τ hτ q))) :=
  IsClosedImmersion.spec_of_surjective _ (actual_closed_tau_mark_eval_surjective τ hτ q)

end
end BiranII.OriginalMarkedClosedTauImmersion
