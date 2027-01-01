import EPIPaperIThicknessClosedPoint

/-! Regularity at the closed fibre implies regularity everywhere by properness and localization. -/
namespace EPI.Incidence.Coble.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {X Y Z U : Scheme.{u}}
variable {I J : X.IdealSheafData} {x : X}
open EPI.Incidence.Coble.TwoBranches
open IsLocalRing
open scoped nonZeroDivisors
variable {D O E : X.IdealSheafData}

open EPI.Incidence.Coble.Hypersurface (principal)
variable {p : X ⟶ SpecOf (PowerSeries K)}

theorem at_generization {y : X} (h : x ⤳ y)
    (q : IsRegularLocalRing (X.presheaf.stalk y)) : IsRegularLocalRing (X.presheaf.stalk x) := by
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  let P := (maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes h).hom
  have : IsLocalization.AtPrime (X.presheaf.stalk x) P :=
    TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes h
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) (X.presheaf.stalk x)).toRingEquiv

theorem from_closed (p : X ⟶ SpecOf (PowerSeries K)) [IsProper p]
    (q : ∀ x : X, p x = closed K → IsRegularLocalRing (X.presheaf.stalk x)) :
    TauCeti.AlgebraicGeometry.IsRegular X := by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  refine isRegular_iff_forall_stalk.mpr ⟨inferInstance,fun x => ?_⟩
  have h : p x ⤳ closed K := specializes_closedPoint (p x)
  obtain ⟨y,a,b⟩ := p.isClosedMap.specializingMap h
  exact at_generization a (q y b)

end
end EPI.Incidence.Coble.Thickness
