import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! The original closed scheme's global functions contain the coefficient
quotient from an open containing support. We do not assert that the open is
affine or that the resulting quotient map is surjective. -/

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

namespace EPI.SchemeClosedTopSectionQuotient

universe u

variable {X : Scheme.{u}} (J : X.IdealSheafData) (W : X.Opens)
  (h : (J.support : Set X) ⊆ (W : Set X))

/-- A pullback equality for the original ideal implies support containment;
no isomorphism of the base morphism away from the marking is used. -/
theorem support_of_comap_eq {Y : Scheme.{u}} (π : X ⟶ Y)
    (I : Y.IdealSheafData) (U : Y.Opens) (hJ : J = I.comap π)
    (hI : (I.support : Set Y) ⊆ (U : Set Y)) :
    (J.support : Set X) ⊆ (π ⁻¹ᵁ U : Set X) := by
  intro x hx
  have hpre : x ∈ ((I.comap π).support : Set X) := hJ ▸ hx
  rw [I.support_comap π] at hpre
  change π x ∈ U
  exact hI (show π x ∈ (I.support : Set Y) from hpre)

/-- Exact transport from the full inverse image of W in the actual closed
subscheme to the top open of that very scheme. -/
noncomputable def closedTopTransport :
    Γ(J.subscheme, J.subschemeι ⁻¹ᵁ W) ⟶ Γ(J.subscheme, (⊤ : J.subscheme.Opens)) :=
  J.subscheme.presheaf.map
    (eqToHom (show (⊤ : J.subscheme.Opens) = J.subschemeι ⁻¹ᵁ W from
      (top_unique fun x _ => h (J.range_subschemeι ▸ Set.mem_range_self x)).symm)).op

theorem closedTopTransport_isIso : IsIso (closedTopTransport J W h) := by
  unfold closedTopTransport
  rw [eqToHom_op]
  exact Functor.map_isIso _ _

/-- The original section ring map, followed only by transport of opens. -/
noncomputable def closedTopReadback :
    Γ(X, W) →+* Γ(J.subscheme, (⊤ : J.subscheme.Opens)) :=
  (closedTopTransport J W h).hom.comp (J.subschemeι.app W).hom

theorem closedTopReadback_eq_zero_iff (f : Γ(X, W)) :
    closedTopReadback J W h f = 0 ↔ f ∈ J.sections W := by
  let T := (closedTopTransport J W h).hom
  have hT : Function.Injective T :=
    ((ConcreteCategory.isIso_iff_bijective (closedTopTransport J W h)).mp
      (closedTopTransport_isIso J W h)).1
  have hi : f ∈ J.sections W ↔ (J.subschemeι.app W).hom f = 0 := J.mem_sections_iff
  change T ((J.subschemeι.app W).hom f) = 0 ↔ f ∈ J.sections W
  refine ⟨fun hf => hi.mpr (hT (hf.trans T.map_zero.symm)), fun hf => ?_⟩
  exact (congrArg (fun z : Γ(J.subscheme, J.subschemeι ⁻¹ᵁ W) => T z) (hi.mp hf)).trans
    T.map_zero

/-- The literal section coefficient quotient injects into the true global
section ring of the same closed subscheme. -/
noncomputable def closedTopQuotient :
    (Γ(X, W) ⧸ J.sections W) →+* Γ(J.subscheme, (⊤ : J.subscheme.Opens)) :=
  Ideal.Quotient.lift (J.sections W) (closedTopReadback J W h) fun f hf =>
    (closedTopReadback_eq_zero_iff J W h f).mpr hf

theorem closedTopQuotient_mk (f : Γ(X, W)) :
    closedTopQuotient J W h (Ideal.Quotient.mk (J.sections W) f) =
      closedTopReadback J W h f := rfl

theorem closedTopQuotient_injective : Function.Injective (closedTopQuotient J W h) := by
  have hk : RingHom.ker (closedTopReadback J W h) ≤ J.sections W := by
    intro f hf
    exact (closedTopReadback_eq_zero_iff J W h f).mp (RingHom.mem_ker.mp hf)
  exact RingHom.lift_injective_of_ker_le_ideal (J.sections W)
    (fun f hf => (closedTopReadback_eq_zero_iff J W h f).mpr hf) hk

end EPI.SchemeClosedTopSectionQuotient
