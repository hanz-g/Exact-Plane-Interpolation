import EPIPaperIThicknessTime

/-! Over the closed point of the formal disk the chosen germ is in the maximal ideal. -/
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

abbrev closed (K : Type u) [Field K] : SpecOf (PowerSeries K) :=
  IsLocalRing.closedPoint (PowerSeries K)

theorem time0_closed (K : Type u) [Field K] :
    ¬ IsUnit (time0 (K:=K) (closed K)) := by
  let x : PrimeSpectrum (PowerSeries K) := closed K
  let e : Localization.AtPrime x.asIdeal ≃+* ↑((SpecOf (PowerSeries K)).presheaf.stalk x) :=
    (AlgebraicGeometry.Spec.stalkIso (.of (PowerSeries K)) x).commRingCatIsoToRingEquiv.symm
  intro h
  have u := h.map e.symm
  change IsUnit (e.symm (e (algebraMap (PowerSeries K) _ PowerSeries.X))) at u
  rw [e.symm_apply_apply,IsLocalization.AtPrime.isUnit_to_map_iff _ x.asIdeal] at u
  apply u
  change PowerSeries.X ∈ maximalIdeal (PowerSeries K)
  rw [PowerSeries.maximalIdeal_eq_span_X]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem time_nonunit (h : p x = closed K) :
    time p x ∈ maximalIdeal (X.presheaf.stalk x) := by
  by_contra u
  have v : IsUnit (time0 (K:=K) (p x)) :=
    isUnit_of_map_unit (p.stalkMap x).hom _ (notMem_maximalIdeal.mp u)
  rw [h] at v
  exact time0_closed K v

end
end EPI.Incidence.Coble.Thickness
