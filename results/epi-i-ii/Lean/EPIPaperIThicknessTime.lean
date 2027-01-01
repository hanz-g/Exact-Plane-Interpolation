import EPIPaperIThicknessInside

/-! Take the germ of the given parameter itself, preserving its non-zero-divisor property by flatness. -/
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

def time0 (x : PrimeSpectrum (PowerSeries K)) :
    (SpecOf (PowerSeries K)).presheaf.stalk x :=
  (AlgebraicGeometry.Spec.stalkIso (.of (PowerSeries K)) x).inv.hom
    (algebraMap (PowerSeries K) (Localization.AtPrime x.asIdeal) PowerSeries.X)

def time (p : X ⟶ SpecOf (PowerSeries K)) (x : X) : X.presheaf.stalk x :=
  (p.stalkMap x).hom (time0 (K:=K) (p x))

theorem time0_regular (x : PrimeSpectrum (PowerSeries K)) : time0 x ∈
    nonZeroDivisors ((SpecOf (PowerSeries K)).presheaf.stalk x) := by
  let e : Localization.AtPrime x.asIdeal ≃+* ↑((SpecOf (PowerSeries K)).presheaf.stalk x) := (AlgebraicGeometry.Spec.stalkIso (.of (PowerSeries K)) x).commRingCatIsoToRingEquiv.symm
  have : IsDomain (↑((SpecOf (PowerSeries K)).presheaf.stalk x)) :=
    Function.Injective.isDomain e.symm e.symm.injective
  apply mem_nonZeroDivisors_of_ne_zero
  exact (map_ne_zero_iff e e.injective).mpr
    ((map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime x.asIdeal)
      x.asIdeal.primeCompl_le_nonZeroDivisors)).mpr PowerSeries.X_ne_zero)

theorem time_regular (p : X ⟶ SpecOf (PowerSeries K)) [Flat p] (x : X) :
    time p x ∈ nonZeroDivisors (X.presheaf.stalk x) :=
  (Flat.stalkMap p x).map_mem_nonZeroDivisors (time0_regular (p x))

theorem parameter (p : X ⟶ SpecOf (PowerSeries K)) (x : X) :
    ((principal (PowerSeries.X : PowerSeries K)).comap p).stalkIdeal x =
      Ideal.span {time p x} := by
  rw [stalkIdeal_comap]
  unfold principal BlowCenter.sheaf
  refine (congrArg (Ideal.map (p.stalkMap x).hom)
    (stalkIdeal_ofIdealTop_map_ΓSpecIso_inv (R:=.of (PowerSeries K))
      (Ideal.span {PowerSeries.X}) (p x))).trans ?_
  simp only [Ideal.map_span,Set.image_singleton]
  rfl

end
end EPI.Incidence.Coble.Thickness
