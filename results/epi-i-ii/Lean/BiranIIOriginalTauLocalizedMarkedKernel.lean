import BiranIIOriginalPhysicalTauParameter
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.Away.Basic

/-! The actual section maps on the restriction by one parameter
denominator. R[1/D] and (R/(τ))[1/μ(D)] are the exact target rings. -/
namespace BiranII.OriginalTauLocalizedMarkedKernel

open MvPolynomial
open BiranII.OriginalMarkedCentralTauOpen BiranII.OriginalMarkedClosedTauImmersion
open BiranII.OriginalPhysicalTauParameter

set_option autoImplicit false

noncomputable section
universe u

private theorem map_powers_of_denominator {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (a : A) (b : B) (h : f a = b) :
    (Submonoid.powers a).map f = Submonoid.powers b :=
  (Submonoid.map_powers f a).trans (congrArg Submonoid.powers h)

private def mapAwayOnReadback {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (a : A) (b : B) (h : f a = b) :
    Localization.Away a →+* Localization.Away b :=
  IsLocalization.map (Localization.Away b) f
    ((map_powers_of_denominator f a b h).symm ▸ (Submonoid.powers a).le_comap_map)

private theorem mapAwayOnReadback_on_base {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (a : A) (b : B) (h : f a = b) (z : A) :
    mapAwayOnReadback f a b h (algebraMap A (Localization.Away a) z) =
      algebraMap B (Localization.Away b) (f z) := by
  unfold mapAwayOnReadback
  exact IsLocalization.map_eq _ _

private theorem mapAwayOnReadback_ker {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (a : A) (b : B) (h : f a = b) :
    RingHom.ker (mapAwayOnReadback f a b h) =
      (RingHom.ker f).map (algebraMap A (Localization.Away a)) :=
  IsLocalization.ker_map (S := Localization.Away a) (Localization.Away b) f
    (map_powers_of_denominator f a b h)

variable {R : Type u} [CommRing R] [IsDomain R] (τ : R) (hτ : τ ≠ 0) (D : R)

local notation "A" => firstDNCActualTauChart τ hτ
local notation "A₀" => tauClosedRing τ hτ
local notation "k" => Ideal.Quotient.mk (tauParameterCut τ hτ)
local notation "μ" => Ideal.Quotient.mk (Ideal.span (Set.singleton τ : Set R))
local notation "c" => originalActualTauParameterCoeff τ hτ

abbrev actualTauLocalizedRing := Localization.Away (c D)
abbrev actualClosedTauLocalizedRing := Localization.Away (k (c D))

def actualLocalizedTauMarkEval (q : Fin 2 → R) :
    actualTauLocalizedRing τ hτ D →+* Localization.Away D :=
  mapAwayOnReadback (firstDNCMarkedTauChartEval τ hτ q) (c D) D
    (firstDNCMarkedTauChartEval_coeff τ hτ q D)

def actualLocalizedClosedTauMarkEval (q : Fin 2 → R) :
    actualClosedTauLocalizedRing τ hτ D →+* Localization.Away (μ D) :=
  mapAwayOnReadback (tauMarkedClosedEval τ hτ q) (k (c D)) (μ D)
    (actual_closed_tau_mark_eval_coeff τ hτ q D)

def actualLocalizedTauPhysicalCut :
    actualTauLocalizedRing τ hτ D →+* actualClosedTauLocalizedRing τ hτ D :=
  IsLocalization.Away.map (actualTauLocalizedRing τ hτ D)
    (actualClosedTauLocalizedRing τ hτ D) k (c D)

theorem actual_localized_tau_mark_on_base (q : Fin 2 → R) (z : A) :
    actualLocalizedTauMarkEval τ hτ D q
      (algebraMap A (actualTauLocalizedRing τ hτ D) z) =
      algebraMap R (Localization.Away D) (firstDNCMarkedTauChartEval τ hτ q z) :=
  mapAwayOnReadback_on_base (firstDNCMarkedTauChartEval τ hτ q) (c D) D
    (firstDNCMarkedTauChartEval_coeff τ hτ q D) z

theorem actual_localized_closed_tau_mark_on_base (q : Fin 2 → R) (z : A₀) :
    actualLocalizedClosedTauMarkEval τ hτ D q
      (algebraMap A₀ (actualClosedTauLocalizedRing τ hτ D) z) =
      algebraMap (R ⧸ Ideal.span ({τ} : Set R)) (Localization.Away (μ D))
        (tauMarkedClosedEval τ hτ q z) :=
  mapAwayOnReadback_on_base (tauMarkedClosedEval τ hτ q) (k (c D)) (μ D)
    (actual_closed_tau_mark_eval_coeff τ hτ q D) z

omit [IsDomain R] in
theorem actual_localized_tau_physical_cut_on_base (z : A) :
    actualLocalizedTauPhysicalCut τ hτ D (algebraMap A (actualTauLocalizedRing τ hτ D) z) =
      algebraMap A₀ (actualClosedTauLocalizedRing τ hτ D) (k z) := by
  unfold actualLocalizedTauPhysicalCut IsLocalization.Away.map
  exact IsLocalization.map_eq _ _

theorem actual_localized_tau_mark_kernel (q : Fin 2 → R) :
    RingHom.ker (actualLocalizedTauMarkEval τ hτ D q) =
      (RingHom.ker (firstDNCMarkedTauChartEval τ hτ q)).map
        (algebraMap A (actualTauLocalizedRing τ hτ D)) :=
  mapAwayOnReadback_ker (firstDNCMarkedTauChartEval τ hτ q) (c D) D
    (firstDNCMarkedTauChartEval_coeff τ hτ q D)

theorem actual_localized_closed_tau_mark_kernel (q : Fin 2 → R) :
    RingHom.ker (actualLocalizedClosedTauMarkEval τ hτ D q) =
      (RingHom.ker (tauMarkedClosedEval τ hτ q)).map
        (algebraMap A₀ (actualClosedTauLocalizedRing τ hτ D)) :=
  mapAwayOnReadback_ker (tauMarkedClosedEval τ hτ q) (k (c D)) (μ D)
    (actual_closed_tau_mark_eval_coeff τ hτ q D)

end
end BiranII.OriginalTauLocalizedMarkedKernel
